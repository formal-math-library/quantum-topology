import Canon.Lemmas.QuantumAffine.Lowering
import Mathlib.LinearAlgebra.Prod

/-!
# Simple modules are determined by their highest monomial

Two simple modules with highest vectors of the same monomial are isomorphic, and characters whose
monomials lie below pairwise distinct highest monomials of multiplicity one are linearly
independent. Together these give the injectivity of the q-character.
-/

open Module

namespace QuantumAffine

variable {K I V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

namespace LoopAction

variable {C : I → I → ℤ} {d : I → ℕ} {q : Kˣ}

/-- A relation between operators holds on a product when it holds on both factors. -/
theorem exchangeRelations_prodMap {φ : CartanIndex I → End K V} {φ' : CartanIndex I → End K W}
    {t : I → K} {x : ℤ → End K V} {x' : ℤ → End K W} (h : ExchangeRelations φ t x)
    (h' : ExchangeRelations φ' t x') :
    ExchangeRelations (fun y => (φ y).prodMap (φ' y)) t fun n => (x n).prodMap (x' n) where
  zero j n := LinearMap.ext fun w =>
    Prod.ext (LinearMap.congr_fun (h.zero j n) w.1) (LinearMap.congr_fun (h'.zero j n) w.2)
  plus j m n := LinearMap.ext fun w =>
    Prod.ext (LinearMap.congr_fun (h.plus j m n) w.1) (LinearMap.congr_fun (h'.plus j m n) w.2)
  minus j m n := LinearMap.ext fun w =>
    Prod.ext (LinearMap.congr_fun (h.minus j m n) w.1) (LinearMap.congr_fun (h'.minus j m n) w.2)

/-- The action on a direct sum. -/
def prod (A : LoopAction C d q V) (B : LoopAction C d q W) (hA : A.IsFull) (hB : B.IsFull) :
    LoopAction C d q (V × W) where
  xPlus i n := (A.xPlus i n).prodMap (B.xPlus i n)
  xMinus i n := (A.xMinus i n).prodMap (B.xMinus i n)
  cartan x := (A.cartan x).prodMap (B.cartan x)
  cartan_comm x y := LinearMap.ext fun w => Prod.ext
    (LinearMap.congr_fun (A.cartan_comm x y).eq w.1)
    (LinearMap.congr_fun (B.cartan_comm x y).eq w.2)
  cartan_zero_mul j := LinearMap.ext fun w => Prod.ext
    (LinearMap.congr_fun (A.cartan_zero_mul j) w.1) (LinearMap.congr_fun (B.cartan_zero_mul j) w.2)
  lowering_exchange i := exchangeRelations_prodMap (A.lowering_exchange i) (B.lowering_exchange i)
  raising_exchange i := exchangeRelations_prodMap (A.raising_exchange i) (B.raising_exchange i)
  commutator_ne i j n m h := LinearMap.ext fun w => Prod.ext
    (LinearMap.congr_fun (A.commutator_ne i j n m h).eq w.1)
    (LinearMap.congr_fun (B.commutator_ne i j n m h).eq w.2)
  commutator i := Or.inr fun n m => LinearMap.ext fun w => by
    have h1 := LinearMap.congr_fun (hA i n m) w.1
    have h2 := LinearMap.congr_fun (hB i n m) w.2
    simp only [cartanDifference] at h1 h2 ⊢
    split_ifs at h1 h2 ⊢ <;> exact Prod.ext h1 h2

/-- Two simple modules with highest vectors of the same monomial are isomorphic. -/
theorem exists_equiv_of_highest [IsAlgClosed K] [FiniteDimensional K V] [FiniteDimensional K W]
    [Fintype I] [DecidableEq I] (hdiag : ∀ i, C i i = 2) (hoff : ∀ i j, i ≠ j → C i j ≤ 0)
    (hd : ∀ i, 0 < d i) (hd' : ∀ i, (q : K) ^ d i - ((q : K) ^ d i)⁻¹ ≠ 0)
    (hq : ¬ IsOfFinOrder q) (hsh : ShortStrings C d) (A : LoopAction C d q V)
    (B : LoopAction C d q W) (hA : A.IsSimple) (hB : B.IsSimple) (hAf : A.IsFull) (hBf : B.IsFull)
    {m : I × Kˣ →₀ ℤ} {v : V} {w : W}
    (hv0 : v ≠ 0) (hw0 : w ≠ 0) (hv : ∀ x, A.cartan x v = monomialEigen d q m x • v)
    (hw : ∀ x, B.cartan x w = monomialEigen d q m x • w) (hvp : ∀ i n, A.xPlus i n v = 0)
    (hwp : ∀ i n, B.xPlus i n w = 0) :
    ∃ e : V ≃ₗ[K] W, (∀ i n u, e (A.xPlus i n u) = B.xPlus i n (e u)) ∧
      (∀ i n u, e (A.xMinus i n u) = B.xMinus i n (e u)) ∧
      ∀ x u, e (A.cartan x u) = B.cartan x (e u) := by
  set P := A.prod B hAf hBf
  set p := monomialEigen d q m
  have hz : ∀ x, P.cartan x (v, w) = p x • (v, w) := fun x => Prod.ext (hv x) (hw x)
  have hzp : ∀ i n, P.xPlus i n (v, w) = 0 := fun i n => Prod.ext (hvp i n) (hwp i n)
  set Z := ⨆ k, P.layer (v, w) k with hZ
  have hst := fun i n x => P.iSup_layer_stable hd' hz hzp i n x
  have hZc : ∀ x, ∀ u ∈ Z, P.cartan x u ∈ Z := fun x u hu =>
    (iSup_le fun k z hz' => le_iSup (P.layer (v, w)) k (P.mapsTo_layer hz k x hz') :
      Z ≤ Z.comap (P.cartan x)) hu
  have hvw : (v, w) ∈ Z := le_iSup (P.layer (v, w)) 0 (Submodule.mem_span_singleton_self _)
  have hZtop : Z ≤ Submodule.span K {(v, w)} ⊔ P.otherSpaces p := iSup_le fun k => by
    rcases k with - | k
    · exact le_sup_left
    · exact (P.layer_succ_le_otherSpaces hdiag hoff hd hq hsh hz k).trans le_sup_right
  have hp0 : ∀ u : V × W, (∀ x, P.cartan x u = p x • u) → u ∈ P.lSpace p := fun u hu =>
    (Submodule.mem_iInf _).mpr fun x =>
      End.eigenspace_le_maxGenEigenspace (End.mem_eigenspace_iff.mpr (hu x))
  -- a highest vector in `Z` is a multiple of `(v, w)`
  have hline : ∀ u ∈ Z, (∀ x, P.cartan x u = p x • u) → u ∈ Submodule.span K {(v, w)} := by
    intro u hu hev
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (hZtop hu)
    have hla : a ∈ P.lSpace p :=
      (Submodule.span_singleton_le_iff_mem _ _).mpr (hp0 _ hz) ha
    rw [(Submodule.disjoint_def.mp (P.iSupIndep_lSpace p)) b
      ((Submodule.add_mem_iff_right _ hla).mp (hp0 _ hev)) hb, add_zero]
    exact ha
  have hker : ∀ u : V, ((u, 0) : V × W) ∈ Z → u = 0 := by
    let N : Submodule K V := Z.comap (LinearMap.inl K V W)
    have hmem : ∀ u, u ∈ N ↔ ((u, 0) : V × W) ∈ Z := fun u => Iff.rfl
    rcases hA N (fun i n u hu => by
        show ((A.xPlus i n u, 0) : V × W) ∈ Z
        have := (hst i n (.inl (i, 0)) _ ((hmem u).mp hu)).1
        change (A.xPlus i n u, B.xPlus i n 0) ∈ Z at this
        rwa [map_zero] at this)
      (fun i n u hu => by
        show ((A.xMinus i n u, 0) : V × W) ∈ Z
        have := (hst i n (.inl (i, 0)) _ ((hmem u).mp hu)).2.1
        change (A.xMinus i n u, B.xMinus i n 0) ∈ Z at this
        rwa [map_zero] at this)
      (fun x u hu => by
        show ((A.cartan x u, 0) : V × W) ∈ Z
        have := hZc x _ ((hmem u).mp hu)
        change (A.cartan x u, B.cartan x 0) ∈ Z at this
        rwa [map_zero] at this) with hN | hN
    · exact fun u hu => (Submodule.mem_bot K).mp (hN ▸ (hmem u).mpr hu)
    · exfalso
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp
        (hline (v, 0) ((hmem v).mp (hN ▸ Submodule.mem_top))
          fun x => Prod.ext (hv x) (by simp [P, prod]))
      have h1 : r • v = v := congrArg Prod.fst hr
      have h2 : r • w = 0 := congrArg Prod.snd hr
      rw [(smul_eq_zero.mp h2).resolve_right hw0, zero_smul] at h1
      exact hv0 h1.symm
  have hker' : ∀ u : W, ((0, u) : V × W) ∈ Z → u = 0 := by
    let N : Submodule K W := Z.comap (LinearMap.inr K V W)
    have hmem : ∀ u, u ∈ N ↔ ((0, u) : V × W) ∈ Z := fun u => Iff.rfl
    rcases hB N (fun i n u hu => by
        show ((0, B.xPlus i n u) : V × W) ∈ Z
        have := (hst i n (.inl (i, 0)) _ ((hmem u).mp hu)).1
        change (A.xPlus i n 0, B.xPlus i n u) ∈ Z at this
        rwa [map_zero] at this)
      (fun i n u hu => by
        show ((0, B.xMinus i n u) : V × W) ∈ Z
        have := (hst i n (.inl (i, 0)) _ ((hmem u).mp hu)).2.1
        change (A.xMinus i n 0, B.xMinus i n u) ∈ Z at this
        rwa [map_zero] at this)
      (fun x u hu => by
        show ((0, B.cartan x u) : V × W) ∈ Z
        have := hZc x _ ((hmem u).mp hu)
        change (A.cartan x 0, B.cartan x u) ∈ Z at this
        rwa [map_zero] at this) with hN | hN
    · exact fun u hu => (Submodule.mem_bot K).mp (hN ▸ (hmem u).mpr hu)
    · exfalso
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp
        (hline (0, w) ((hmem w).mp (hN ▸ Submodule.mem_top))
          fun x => Prod.ext (by simp [P, prod]) (hw x))
      have h1 : r • v = 0 := congrArg Prod.fst hr
      have h2 : r • w = w := congrArg Prod.snd hr
      rw [(smul_eq_zero.mp h1).resolve_right hv0, zero_smul] at h2
      exact hw0 h2.symm
  -- both projections of `Z` are onto
  have hfst : Z.map (LinearMap.fst K V W) = ⊤ := by
    refine (hA _ (fun i n => ?_) (fun i n => ?_) fun x => ?_).resolve_left fun h => hv0
      ((Submodule.mem_bot K).mp (h ▸ ⟨(v, w), hvw, rfl⟩))
    all_goals rintro _ ⟨u, hu, rfl⟩
    · exact ⟨_, (hst i n (.inl (i, 0)) u hu).1, rfl⟩
    · exact ⟨_, (hst i n (.inl (i, 0)) u hu).2.1, rfl⟩
    · exact ⟨_, hZc x u hu, rfl⟩
  have hsnd : Z.map (LinearMap.snd K V W) = ⊤ := by
    refine (hB _ (fun i n => ?_) (fun i n => ?_) fun x => ?_).resolve_left fun h => hw0
      ((Submodule.mem_bot K).mp (h ▸ ⟨(v, w), hvw, rfl⟩))
    all_goals rintro _ ⟨u, hu, rfl⟩
    · exact ⟨_, (hst i n (.inl (i, 0)) u hu).1, rfl⟩
    · exact ⟨_, (hst i n (.inl (i, 0)) u hu).2.1, rfl⟩
    · exact ⟨_, hZc x u hu, rfl⟩
  let fV : Z →ₗ[K] V := LinearMap.fst K V W ∘ₗ Z.subtype
  let fW : Z →ₗ[K] W := LinearMap.snd K V W ∘ₗ Z.subtype
  have hV : Function.Bijective fV := by
    refine ⟨(injective_iff_map_eq_zero fV).mpr fun ⟨⟨a, b⟩, hu⟩ h => ?_, fun u => ?_⟩
    · obtain rfl : a = 0 := h
      exact Subtype.ext (Prod.ext rfl (hker' b hu))
    · obtain ⟨z, hz', rfl⟩ := hfst.symm ▸ Submodule.mem_top (x := u)
      exact ⟨⟨z, hz'⟩, rfl⟩
  have hW : Function.Bijective fW := by
    refine ⟨(injective_iff_map_eq_zero fW).mpr fun ⟨⟨a, b⟩, hu⟩ h => ?_, fun u => ?_⟩
    · obtain rfl : b = 0 := h
      exact Subtype.ext (Prod.ext (hker a hu) rfl)
    · obtain ⟨z, hz', rfl⟩ := hsnd.symm ▸ Submodule.mem_top (x := u)
      exact ⟨⟨z, hz'⟩, rfl⟩
  let eV := LinearEquiv.ofBijective fV hV
  let eW := LinearEquiv.ofBijective fW hW
  have key : ∀ (f : End K V) (g : End K W), (∀ u ∈ Z, f.prodMap g u ∈ Z) →
      ∀ u, (eV.symm.trans eW) (f u) = g ((eV.symm.trans eW) u) := by
    intro f g hfg u
    obtain ⟨z, rfl⟩ := eV.surjective u
    have h1 : eV ⟨_, hfg z z.2⟩ = f (eV z) := rfl
    rw [← h1]
    simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    rfl
  exact ⟨eV.symm.trans eW, fun i n => key _ _ fun u hu => (hst i n (.inl (i, 0)) u hu).1,
    fun i n => key _ _ fun u hu => (hst i n (.inl (i, 0)) u hu).2.1,
    fun x => key _ _ fun u hu => hZc x u hu⟩

end LoopAction

/-- Characters below pairwise distinct highest monomials, each of multiplicity one, are linearly
independent: a vanishing combination has vanishing coefficients. -/
theorem eq_zero_of_sum_highest [Fintype I] [DecidableEq I] {C : I → I → ℤ} {d : I → ℕ} {q : Kˣ}
    (hd : ∀ i, 0 < d i) (hq : ¬ IsOfFinOrder q) (hs : ShortStrings C d) {ι : Type*}
    (s : Finset ι) {top : ι → (I × Kˣ →₀ ℤ)} (htop : Set.InjOn top s)
    {f : ι → (I × Kˣ →₀ ℤ) → ℤ} (h1 : ∀ k ∈ s, f k (top k) = 1)
    (hbelow : ∀ k ∈ s, ∀ x, f k x ≠ 0 →
      ∃ n, ∃ r ∈ LoopAction.rootSums C d q n, x = top k + r)
    {c : ι → ℤ} (hc : ∀ x, ∑ k ∈ s, c k * f k x = 0) : ∀ k ∈ s, c k = 0 := by
  classical
  let below : ι → ι → Prop := fun k l =>
    RightNegative q (top k - top l) ∧ top k ≠ top l
  have htrans : ∀ {a b e}, below a b → below b e → below a e := fun {a b e} h h' => by
    refine ⟨by simpa using h.1.add h'.1, fun he => ?_⟩
    exact h.1.add_ne_zero h'.1 (sub_ne_zero.mpr h.2) (by rw [he]; abel)
  intro k₀ hk₀
  by_contra hne
  let above : {k // k ∈ s ∧ c k ≠ 0} → {k // k ∈ s ∧ c k ≠ 0} → Prop :=
    fun a b => below b.1 a.1
  have : Finite {k // k ∈ s ∧ c k ≠ 0} := Finite.of_injective
    (fun k => (⟨k.1, k.2.1⟩ : s)) fun a b h => Subtype.ext (congrArg (fun x : s => x.1) h)
  have : IsTrans _ above := ⟨fun _ _ _ h h' => htrans h' h⟩
  have : Std.Irrefl above := ⟨fun k h => h.2 rfl⟩
  obtain ⟨⟨k, hk, hck⟩, -, hmax⟩ := (Finite.wellFounded_of_trans_of_irrefl above).has_min
    Set.univ ⟨⟨k₀, hk₀, hne⟩, trivial⟩
  refine hck ?_
  have h := hc (top k)
  rw [Finset.sum_eq_single k, h1 k hk, mul_one] at h
  · exact h
  · intro l hl hlk
    by_contra hl0
    obtain ⟨n, r, hr, hx⟩ := hbelow l hl _ (right_ne_zero_of_mul hl0)
    refine hmax ⟨l, hl, left_ne_zero_of_mul hl0⟩ trivial ⟨?_, fun he => hlk (htop hl hk he.symm)⟩
    show RightNegative q (top k - top l)
    rw [show top k - top l = r from sub_eq_iff_eq_add'.mpr hx]
    exact (LoopAction.rightNegative_rootSums hd hq hs n r hr).1
  · exact fun h => absurd hk h

end QuantumAffine
