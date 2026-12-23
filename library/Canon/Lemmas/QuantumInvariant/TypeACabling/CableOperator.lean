/-
The operator of a cabled braid between intertwiners is the operator of the braid.
-/
import Canon.Lemmas.QuantumInvariant.TypeACabling.BundleBraid
import Canon.Lemmas.QuantumInvariant.TypeACabling.CrossingIntertwiner
import Canon.Lemmas.Braid.Geometric

/-!
# The operator of a cabled braid

The strands of a braid word carry labels `ℓ`, each with a number `m ℓ` of parallel strands and an
intertwiner `A ℓ` from a block of a sum of highest weight modules to the `m ℓ`-th tensor power.
The cable of the word (`Braid.cableBraid`) replaces a letter by the crossing of the two
bundles.  Its operator after the tensor product of the intertwiners is the tensor product of the
intertwiners after the operator of the word (`QuantumInvariant.braidOp_cableBraid_mul_cableMat`).
-/

namespace QuantumInvariant

open IsLinkValue SiteMatrix QuantumGroup

variable {L : Type*} (m : L → ℕ) {n : ℕ}

variable {K : Type*} [Field K] {ι σ : Type*} [Fintype ι] [DecidableEq ι] [Inhabited ι]
  [Fintype σ] [DecidableEq σ]

/-- A labelling of slots as a function of all natural numbers. -/
def natExt {M : ℕ} (f : Fin M → ι) (k : ℕ) : ι :=
  if h : k < M then f ⟨k, h⟩ else default

/-- The tensor product of the intertwiners of the labels, each on its bundle. -/
def cableMat (A : ∀ ℓ, Matrix (Fin (m ℓ) → ι) σ K) (M : ℕ) (κ : Fin n → L) :
    Matrix (Fin M → ι) (Fin n → σ) K :=
  Matrix.of fun f g => ∏ j : Fin n,
    A (κ j) (fun k => natExt f (bundleOffset m κ j + k)) (g j)

omit [DecidableEq ι] [Inhabited ι] [Fintype σ] [DecidableEq σ] in
/-- The entries of an operator on some sites times a matrix. -/
theorem embedOp_mul_apply {κ κ' τ : Type*} [Fintype κ] [DecidableEq κ] [Fintype κ']
    [DecidableEq κ'] [DecidableEq ι] {φ : κ → κ'} (hφ : Function.Injective φ)
    (X : Matrix (κ → ι) (κ → ι) K) (B : Matrix (κ' → ι) τ K) (f : κ' → ι) (g : τ) :
    (embedOp φ X * B) f g = ∑ t : κ → ι, X (f ∘ φ) t * B (Function.extend φ t f) g := by
  rw [Matrix.mul_apply]
  exact embedOp_mulVec_apply hφ X (fun h => B h g) f

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {s : Kˣ}
  {ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K}
  {ρ' : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix σ σ K}

variable (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) {col : ι → I → ℤ}
  (hρ : IsHighestWeightSum C s ρ col) {c : Matrix (ι × ι) (ι × ι) K}
  (hc : IsUnit c.det) (hbr : IsBraiding C s ρ c)
  (hybe : siteOp (n := 3) 0 c * siteOp (n := 3) 1 c * siteOp (n := 3) 0 c =
    siteOp (n := 3) 1 c * siteOp (n := 3) 0 c * siteOp (n := 3) 1 c)
  {col' : σ → I → ℤ} (hρ' : IsHighestWeightSum C s ρ' col') {w₀ : List I}
  (hw₀ : C.IsLongestWord w₀) {wt : L → I → ℤ} {A : ∀ ℓ, Matrix (Fin (m ℓ) → ι) σ K}
  (hA : ∀ ℓ u, tensorPowRep C s ρ (m ℓ) u * A ℓ = A ℓ * ρ' u)
  (hAwt : ∀ ℓ f q, col' q ≠ wt ℓ → A ℓ f q = 0)

include hq hρ hbr hρ' hw₀ hA hAwt in
/-- **One crossing of two bundles.** -/
theorem braidOp_bundleBraid_mul_cableMat {M : ℕ} (κ : Fin n → L) (hM : ∑ j, m (κ j) = M)
    (i : Fin (n - 1)) :
    (braidOp c hc hybe M (bundleBraid m κ M i)).unop * cableMat m A M κ =
      cableMat m A M (κ ∘ Braid.slotSwap i) *
        siteOp i (braiding C s ρ' ρ' w₀) := by
  set cS := braiding C s ρ' ρ' w₀ with hcS
  set p := fstSlot i with hp
  set q := sndSlot i with hq'
  have hpq : p ≠ q := fstSlot_ne_sndSlot i
  set κ' := κ ∘ Braid.slotSwap i with hκ'
  set o := bundleOffset m κ i.val with ho
  set a := m (κ p) with ha
  set b := m (κ q) with hb
  have hoq : bundleOffset m κ q = o + a := bundleOffset_succ m κ p
  have hend : o + a + b ≤ M := hM ▸ hoq ▸ bundleOffset_add_le_sum m κ q
  let φ : Fin (a + b) → Fin M := fun l => ⟨o + l, by omega⟩
  have hφ : Function.Injective φ := fun l l' h => Fin.ext (by
    have := congrArg Fin.val h
    simp only [φ] at this
    omega)
  have hop : (braidOp c hc hybe M (bundleBraid m κ M i)).unop = embedOp φ (bundleCross c a b) :=
    braidOp_blockProd c hc hybe φ fun l => rfl
  have hκ'p : κ' p = κ q := congrArg κ (Equiv.swap_apply_left _ _)
  have hκ'q : κ' q = κ p := congrArg κ (Equiv.swap_apply_right _ _)
  have hκ'j : ∀ j, j ≠ p → j ≠ q → κ' j = κ j := fun j h1 h2 =>
    congrArg κ (Equiv.swap_apply_of_ne_of_ne h1 h2)
  have ho' : bundleOffset m κ' p = o := bundleOffset_comp_slotSwap m κ i (by simp [hp, fstSlot])
  have hoq' : bundleOffset m κ' q = o + b := by
    rw [show bundleOffset m κ' q = bundleOffset m κ' p + m (κ' p) from bundleOffset_succ m κ' p,
      ho', hκ'p]
  have hfac : ∀ {ℓ ℓ' : L} (_ : ℓ = ℓ') {u u' : ℕ} (_ : u = u') (h h' : Fin M → ι) (r : σ)
      (_ : ∀ k : Fin (m ℓ'), natExt h (u' + k) = natExt h' (u' + k)),
      A ℓ (fun k => natExt h (u + k)) r = A ℓ' (fun k => natExt h' (u' + k)) r := by
    rintro ℓ ℓ' rfl u u' rfl h h' r hh
    exact congrArg (fun v => A ℓ v r) (funext hh)
  have hout : ∀ (t : Fin (a + b) → ι) (f : Fin M → ι) (j : Fin n), j ≠ p → j ≠ q →
      ∀ k : Fin (m (κ j)), natExt (Function.extend φ t f) (bundleOffset m κ j + k) =
        natExt f (bundleOffset m κ j + k) := by
    intro t f j hjp hjq k
    have hle := (bundleOffset_add_le_sum m κ j).trans hM.le
    rw [natExt, natExt, dif_pos (by omega), dif_pos (by omega)]
    refine Function.extend_apply' _ _ _ ?_
    rintro ⟨l, hl⟩
    have h2 : o + l.val = bundleOffset m κ j + k := congrArg Fin.val hl
    have hl' := l.isLt
    have hjp' : j.val ≠ i.val := fun e => hjp (Fin.ext e)
    have hjq' : j.val ≠ i.val + 1 := fun e => hjq (Fin.ext e)
    rcases lt_or_gt_of_ne hjp' with h | h
    · have := bundleOffset_add_le m κ (j := j) h
      omega
    · have := bundleOffset_add_le m κ (j := q) (l := j.val) (show i.val + 1 < j.val by omega)
      rw [hoq] at this
      omega
  have hin : ∀ (t : Fin (a + b) → ι) (f : Fin M → ι) (l : Fin (a + b)),
      natExt (Function.extend φ t f) (o + l) = t l := fun t f l => by
    rw [natExt, dif_pos (by omega)]
    exact hφ.extend_apply t f l
  have hφf : ∀ (f : Fin M → ι) (l : Fin (a + b)), natExt f (o + l) = (f ∘ φ) l := fun f l => by
    rw [natExt, dif_pos (by omega)]
    rfl
  ext f g
  set rest := ∏ j ∈ (Finset.univ.erase p).erase q,
    A (κ j) (fun k => natExt f (bundleOffset m κ j + k)) (g j) with hrest
  set d := fun (l : Fin b) => (⟨l, by omega⟩ : Fin (a + b)) with hd
  set e := fun (l : Fin a) => (⟨b + l, by omega⟩ : Fin (a + b)) with he
  have hL : ∀ t : Fin (a + b) → ι, cableMat m A M κ (Function.extend φ t f) g =
      pairMat (Fin.castAdd b) (Fin.natAdd a) (A (κ p)) (A (κ q)) t (g p, g q) * rest := by
    intro t
    rw [cableMat, Matrix.of_apply, prod_eq_mul_mul_prod_erase hpq, pairMat, Matrix.of_apply,
      hrest]
    congr 1
    · congr 1
      · exact congrArg (fun v => A (κ p) v (g p)) (funext fun k =>
          hin t f (Fin.castAdd b k))
      · refine congrArg (fun v => A (κ q) v (g q)) (funext fun k => ?_)
        rw [hoq, Nat.add_assoc]
        exact hin t f (Fin.natAdd a k)
    · refine Finset.prod_congr rfl fun j hj => ?_
      obtain ⟨h1, h2, -⟩ := (Finset.mem_erase.1 hj).imp_right Finset.mem_erase.1
      exact hfac rfl rfl _ _ _ (hout t f j h2 h1)
  have hR : ∀ u v : σ, cableMat m A M κ' f (Function.update (Function.update g p u) q v) =
      pairMat d e (A (κ q)) (A (κ p)) (f ∘ φ) (u, v) * rest := by
    intro u v
    rw [cableMat, Matrix.of_apply, prod_eq_mul_mul_prod_erase hpq, pairMat, Matrix.of_apply,
      hrest]
    congr 1
    · congr 1
      · rw [Function.update_of_ne hpq, Function.update_self]
        refine (hfac hκ'p ho' f f u fun k => rfl).trans
          (congrArg (fun w => A (κ q) w u) (funext fun k => hφf f (d k)))
      · rw [Function.update_self]
        refine (hfac hκ'q hoq' f f v fun k => rfl).trans
          (congrArg (fun w => A (κ p) w v) (funext fun k => ?_))
        rw [Nat.add_assoc]
        exact hφf f (e k)
    · refine Finset.prod_congr rfl fun j hj => ?_
      obtain ⟨h1, h2, -⟩ := (Finset.mem_erase.1 hj).imp_right Finset.mem_erase.1
      rw [Function.update_of_ne h1, Function.update_of_ne h2]
      exact hfac (hκ'j j h2 h1)
        (bundleOffset_comp_slotSwap m κ i fun e => h1 (Fin.ext e)) f f _ fun k => rfl
  rw [hop, embedOp_mul_apply hφ]
  simp only [hL, ← mul_assoc, ← Finset.sum_mul]
  have key := congrFun (congrFun (bundleCross_mul_pairMat hq hρ hc hbr hρ' hw₀ (hA (κ p))
    (hA (κ q)) (hAwt (κ p)) (hAwt (κ q))) (f ∘ φ)) (g p, g q)
  rw [Matrix.mul_apply, Matrix.mul_apply] at key
  refine (congrArg (· * rest) key).trans ?_
  rw [Finset.sum_mul, Matrix.mul_apply, siteOp_eq_pair]
  symm
  refine Eq.trans (Finset.sum_congr rfl fun h _ => ?_)
    ((sum_agree_two hpq g fun h => cableMat m A M κ' f h * cS (h p, h q) (g p, g q)).trans ?_)
  · rw [pair_apply]
    by_cases hh : ∀ l, l ≠ p → l ≠ q → h l = g l
    · rw [if_pos hh, if_pos fun l h1 h2 => (hh l h1 h2).symm]
    · rw [if_neg hh, if_neg fun h' => hh fun l h1 h2 => (h' l h1 h2).symm, mul_zero]
  · refine Finset.sum_congr rfl fun uv _ => ?_
    rw [hR, Function.update_self, Function.update_of_ne hpq, Function.update_self]
    ring

include hq hρ hbr hρ' hw₀ hA hAwt in
/-- **The operator of a cabled braid between intertwiners is the operator of the braid.** -/
theorem braidOp_cableBraid_mul_cableMat (κ : Fin n → L) {M : ℕ} (hM : ∑ a, m (κ a) = M) :
    ∀ (w : List (Fin (n - 1) × Bool)) (e : Fin n ≃ Fin n),
    (braidOp c hc hybe M (Braid.cableBraid (fun a => m (κ a)) hM w e)).unop *
        cableMat m A M (κ ∘ e.symm) =
      cableMat m A M (κ ∘ e.symm ∘ ⇑(Braid.strandPerm w)⁻¹) *
        wordOp (braiding C s ρ' ρ' w₀) w := by
  intro w
  induction w with
  | nil =>
    intro e
    rw [Braid.cableBraid, map_one, MulOpposite.unop_one, Matrix.one_mul, Braid.strandPerm_nil,
      inv_one, wordOp, Matrix.mul_one]
    rfl
  | cons l w ih =>
    intro e
    obtain ⟨i, b⟩ := l
    set κ₀ := κ ∘ e.symm with hκ₀
    set κ' := κ₀ ∘ Braid.slotSwap i with hκ'
    have he : κ ∘ (e.trans (Braid.slotSwap i)).symm = κ' := funext fun x => by
      simp [hκ', hκ₀, Braid.slotSwap]
    have hM₀ : ∑ j, m (κ₀ j) = M := (Equiv.sum_comp e.symm fun a => m (κ a)).trans hM
    have hM' : ∑ j, m (κ' j) = M :=
      (Equiv.sum_comp (Braid.slotSwap i) fun j => m (κ₀ j)).trans hM₀
    have hcol : κ ∘ e.symm ∘ ⇑(Braid.strandPerm ((i, b) :: w))⁻¹ =
        κ' ∘ ⇑(Braid.strandPerm w)⁻¹ := by
      rw [hκ', hκ₀, Braid.strandPerm, mul_inv_rev, Equiv.Perm.coe_mul,
        show (Braid.BraidGroup.adjSwap n i)⁻¹ = Braid.slotSwap i from Equiv.swap_inv _ _]
      rfl
    have hletter : (braidOp c hc hybe M (Braid.cableStep (fun a => m (κ a)) hM e (i, b))).unop *
        cableMat m A M κ₀ = cableMat m A M κ' *
          siteOp i (if b then braiding C s ρ' ρ' w₀ else (braiding C s ρ' ρ' w₀)⁻¹) := by
      cases b with
      | true =>
        rw [cableStep_true]
        exact braidOp_bundleBraid_mul_cableMat m hq hρ hc hbr hybe hρ' hw₀ hA hAwt κ₀ hM₀ i
      | false =>
        have hback : κ' ∘ Braid.slotSwap i = κ₀ := funext fun j =>
          congrArg κ₀ (Equiv.swap_apply_self _ _ j)
        have h := braidOp_bundleBraid_mul_cableMat m hq hρ hc hbr hybe hρ' hw₀ hA hAwt κ' hM' i
        rw [hback] at h
        rw [cableStep_false, show κ ∘ e.symm ∘ Braid.slotSwap i = κ' from rfl]
        obtain ⟨-, hdet⟩ := braiding_exchange_and_isUnit C s ρ' hq hρ' w₀ hw₀
        have h2 := congrArg (fun Z => (braidOp c hc hybe M (bundleBraid m κ' M i)⁻¹).unop * Z *
          siteOp i (braiding C s ρ' ρ' w₀)⁻¹) h
        simp only [← Matrix.mul_assoc] at h2
        rw [← MulOpposite.unop_mul, ← map_mul, mul_inv_cancel, map_one, MulOpposite.unop_one,
          Matrix.one_mul, Matrix.mul_assoc _ (siteOp i (braiding C s ρ' ρ' w₀)), ← siteOp_mul,
          Matrix.mul_nonsing_inv _ hdet, siteOp_one, Matrix.mul_one] at h2
        simpa using h2.symm
    have h := ih (e.trans (Braid.slotSwap i))
    rw [← Function.comp_assoc, he] at h
    rw [Braid.cableBraid, map_mul, MulOpposite.unop_mul, Matrix.mul_assoc, hletter,
      ← Matrix.mul_assoc, h, hcol, wordOp, Matrix.mul_assoc]

end QuantumInvariant
