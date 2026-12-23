/-
The coloured invariant of a closed braid as the framed HOMFLY value of a cable with idempotents.
-/
import Canon.Lemmas.QuantumInvariant.TypeACabling.BlockTensor
import Canon.Lemmas.QuantumInvariant.LinkValueUnique

/-!
# Coloured invariants through cables

Suppose that the module of every label `ℓ` is cut out of the `m ℓ`-th tensor power of a module by
the operator of an idempotent `y ℓ` of the skein algebra, and that the twisted trace of the
operators is the framed HOMFLY value.  Then the state sum of a closed braid whose components carry
these modules is the value of the cabled braid with one idempotent on each component
(`QuantumInvariant.braidValue_eq_skeinTrace_cableBraid`).
-/

namespace QuantumInvariant

open IsLinkValue SiteMatrix QuantumGroup

variable {K : Type*} [Field K] {L : Type*} {m : L → ℕ} {n N : ℕ} (x r : Kˣ)

/-- The element `y (κ a)` on the strands of the cable `a`. -/
noncomputable def cableElt (κ : Fin n → L) (hN : ∑ a, m (κ a) = N)
    (y : ∀ ℓ, Homfly.SkeinAlgebra K (x : K)⁻¹ ((r : K) - (r : K)⁻¹) (m ℓ)) (a : Fin n) :
    Homfly.SkeinAlgebra K (x : K)⁻¹ ((r : K) - (r : K)⁻¹) N :=
  Homfly.SkeinAlgebra.shiftAlg _ _ (Braid.cableOffset (fun a => m (κ a)) (Equiv.refl _) a)
    (Braid.cableOffset_add_le hN _ _) (y (κ a))

variable {x r} {κ : Fin n → L} (hN : ∑ a, m (κ a) = N)
  (y : ∀ ℓ, Homfly.SkeinAlgebra K (x : K)⁻¹ ((r : K) - (r : K)⁻¹) (m ℓ))

/-- The elements on different cables commute. -/
theorem pairwise_commute_cableElt :
    Pairwise fun a b => Commute (cableElt x r κ hN y a) (cableElt x r κ hN y b) := by
  have key : ∀ a b : Fin n, a < b →
      Commute (cableElt x r κ hN y a) (cableElt x r κ hN y b) := fun a b hab => by
    refine Homfly.SkeinAlgebra.commute_shiftAlg _ _ _ _ ?_ _ _
    rw [← bundleOffset_eq_cableOffset, ← bundleOffset_eq_cableOffset]
    exact bundleOffset_add_le m κ (j := a) hab
  intro a b hab
  rcases lt_or_gt_of_ne hab with h | h
  · exact key a b h
  · exact (key b a h).symm

/-- An element on a cable passes through the cabled braid. -/
theorem cableElt_mul_ofBraid (w : List (Fin (n - 1) × Bool))
    (hκ : ∀ a, κ (Braid.strandPerm w a) = κ a) (a : Fin n) :
    cableElt x r κ hN y a *
        Homfly.SkeinAlgebra.ofBraid _ _
          (Braid.cableBraid (fun a => m (κ a)) hN w (Equiv.refl _)) =
      Homfly.SkeinAlgebra.ofBraid _ _
          (Braid.cableBraid (fun a => m (κ a)) hN w (Equiv.refl _)) *
        cableElt x r κ hN y (Braid.strandPerm w a) := by
  have hoff := cableOffset_trans_strandPerm (fun a => m (κ a)) w (fun b => congrArg m (hκ b)) a
  have heq : ∀ {ℓ ℓ' : L} (_ : ℓ = ℓ') (o : ℕ) (h : o + m ℓ ≤ N) (h' : o + m ℓ' ≤ N),
      Homfly.SkeinAlgebra.shiftAlg _ _ o h (y ℓ) =
        Homfly.SkeinAlgebra.shiftAlg _ _ o h' (y ℓ') := by
    rintro ℓ ℓ' rfl o h h'
    rfl
  show _ = _ * cableElt x r κ hN y (Braid.strandPerm w a)
  rw [cableElt, cableElt, heq (hκ a) _ _ (by
    rw [← hoff]; exact Braid.cableOffset_add_le hN _ a)]
  refine Homfly.SkeinAlgebra.shiftAlg_mul_ofBraid _ _ _ _ (fun β => ?_) _
  have h := (shiftHom_mul_cableBraid (fun a => m (κ a)) hN w (Equiv.refl _) a β).eq
  simp only [hoff] at h
  exact h.symm

variable {ι σ : Type*} [Fintype ι] [DecidableEq ι] [Inhabited ι] [Fintype σ] [DecidableEq σ]
  {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {s : Kˣ}
  {ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K}
  {ρ' : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix σ σ K}

variable (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) {col : ι → I → ℤ}
  (hρ : IsHighestWeightSum C s ρ col) {c : Matrix (ι × ι) (ι × ι) K}
  (hc : IsUnit c.det) (hbr : IsBraiding C s ρ c)
  (hybe : siteOp (n := 3) 0 c * siteOp (n := 3) 1 c * siteOp (n := 3) 0 c =
    siteOp (n := 3) 1 c * siteOp (n := 3) 0 c * siteOp (n := 3) 1 c)
  (hquad : (x : K)⁻¹ • c - (x : K) • c⁻¹ = ((r : K) - (r : K)⁻¹) • 1) {v : Kˣ}
  (hskein : ∀ M u, Homfly.skeinTrace x v r M u =
    (powOp (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho))) *
      (skeinOp c hc hybe hquad M u).unop).trace)
  {col' : σ → I → ℤ} (hρ' : IsHighestWeightSum C s ρ' col') {w₀ : List I}
  (hw₀ : C.IsLongestWord w₀) {wt : L → I → ℤ} {A : ∀ ℓ, Matrix (Fin (m ℓ) → ι) σ K}
  {B : ∀ ℓ, Matrix σ (Fin (m ℓ) → ι) K}
  (hA : ∀ ℓ u, tensorPowRep C s ρ (m ℓ) u * A ℓ = A ℓ * ρ' u)
  (hAwt : ∀ ℓ f q, col' q ≠ wt ℓ → A ℓ f q = 0)
  (hBA : ∀ ℓ, B ℓ * A ℓ = Matrix.diagonal fun q => if col' q = wt ℓ then 1 else 0)
  (hAB : ∀ ℓ, A ℓ * B ℓ = (skeinOp c hc hybe hquad (m ℓ) (y ℓ)).unop)
  (hy : ∀ ℓ, y ℓ * y ℓ = y ℓ)

include hq hρ hc hbr hybe hquad hskein hρ' hw₀ hA hAwt hBA hAB hy in
/-- **The coloured invariant is the value of the cable with idempotents.** -/
theorem braidValue_eq_skeinTrace_cableBraid (w : List (Fin (n - 1) × Bool))
    (lab : ReshetikhinTuraev.Component w → L)
    (hN : ∑ a, m (lab (ReshetikhinTuraev.Component.mk w a)) = N) (R : Finset (Fin n))
    (hR : ∀ a, ∃ b ∈ R, (Braid.strandPerm w).SameCycle b a) :
    braidValue C s ρ' col' (braiding C s ρ' ρ' w₀) w
        (fun k μ => if wt (lab k) = μ then 1 else 0) =
      Homfly.skeinTrace x v r N
        (R.noncommProd (cableElt x r (lab ∘ ReshetikhinTuraev.Component.mk w) hN y)
            ((pairwise_commute_cableElt hN y).set_pairwise _) *
          Homfly.SkeinAlgebra.ofBraid _ _
            (Braid.cableBraid (fun a => m (lab (ReshetikhinTuraev.Component.mk w a))) hN w
              (Equiv.refl _))) := by
  classical
  set κ := lab ∘ ReshetikhinTuraev.Component.mk w with hκdef
  have hκ : ∀ a, κ (Braid.strandPerm w a) = κ a := fun a =>
    congrArg lab (ReshetikhinTuraev.Component.mk_strandPerm w a)
  set cS := braiding C s ρ' ρ' w₀ with hcS
  set G := ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)) with hGdef
  set G' := ρ' (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)) with hG'def
  set X := cableElt x r κ hN y with hX
  have hc' : Pairwise fun a b => Commute (X a) (X b) := pairwise_commute_cableElt hN y
  -- all cables may carry their idempotents
  refine Eq.trans ?_ (map_noncommProd_mul_eq (Homfly.skeinTrace x v r N)
    (Homfly.skeinTrace_mul_comm x v r N)
    _ X hc' (fun a => by rw [hX, cableElt, ← map_mul, hy]) (Braid.strandPerm w)
    (fun a => cableElt_mul_ofBraid hN y w hκ a) R hR)
  -- the operator of the idempotents
  set P : ∀ a, Matrix (Fin (m (κ a)) → ι) (Fin (m (κ a)) → ι) K :=
    fun a => A (κ a) * B (κ a) with hP
  have hop : ∀ S : Finset (Fin n), skeinOp c hc hybe hquad N (S.noncommProd X (hc'.set_pairwise _)) =
      MulOpposite.op (blockOp (fun a => m (κ a)) hN fun a => if a ∈ S then P a else 1) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.noncommProd_empty, map_one,
        show (fun a => if a ∈ (∅ : Finset (Fin n)) then P a else 1) = 1 from
          funext fun a => if_neg (Finset.notMem_empty a), map_one, MulOpposite.op_one]
    | insert a S ha ih =>
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, map_mul, ih]
      refine MulOpposite.unop_injective ?_
      rw [MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_op, hX, cableElt,
        skeinOp_shiftAlg (fun a => m (κ a)) hN c hc hybe hquad a, ← hAB, ← map_mul]
      refine congrArg _ (funext fun b => ?_)
      rw [Pi.mul_apply]
      rcases eq_or_ne b a with rfl | hb
      · rw [Pi.mulSingle_eq_same, if_neg ha, if_pos (Finset.mem_insert_self _ S), one_mul]
      · rw [Pi.mulSingle_eq_of_ne hb, mul_one]
        simp [Finset.mem_insert, hb]
  have h1 := hop Finset.univ
  simp only [Finset.mem_univ, if_true] at h1
  -- the intertwiners of all cables
  set 𝔸 := cableMat m A N κ with h𝔸
  set 𝔹 := (cableMat m (fun ℓ => (B ℓ).transpose) N κ).transpose with h𝔹
  have hBA' : 𝔹 * 𝔸 = colourProj col' (wt ∘ κ) := by
    rw [cableMat_transpose_mul_cableMat m κ hN, funext fun a => hBA (κ a), piKron_diagonal,
      colourProj]
    refine congrArg Matrix.diagonal (funext fun f => ?_)
    simp only [Finset.prod_boole, Finset.mem_univ, forall_true_left, funext_iff,
      Function.comp_apply]
  have hG : (powOp G : Matrix (Fin N → ι) (Fin N → ι) K) * 𝔸 =
      𝔸 * (powOp G' : Matrix (Fin n → σ) (Fin n → σ) K) := by
    refine powOp_mul_cableMat m κ hN A fun ℓ => ?_
    rw [← tensorPowRep_K]
    exact hA ℓ _
  have hT : (braidOp c hc hybe N (Braid.cableBraid (fun a => m (κ a)) hN w (Equiv.refl _))).unop *
      𝔸 = 𝔸 * wordOp cS w := by
    have h := braidOp_cableBraid_mul_cableMat m hq hρ hc hbr hybe hρ' hw₀ hA hAwt κ hN w
      (Equiv.refl _)
    have hperm : κ ∘ (Equiv.refl (Fin n)).symm ∘ ⇑(Braid.strandPerm w)⁻¹ = κ := funext fun a => by
      have := hκ ((Braid.strandPerm w)⁻¹ a)
      simpa using this.symm
    rw [hperm] at h
    exact h
  obtain ⟨hexch, -⟩ := braiding_exchange_and_isUnit C s ρ' hq hρ' w₀ hw₀
  refine (braidValue_eq_trace_colourProj C s ρ'
    (fun a b h => by_contra fun hab => h (hρ'.1 _ a b hab)) hexch w (wt ∘ lab)).trans ?_
  rw [hskein, map_mul, skeinOp_ofBraid, h1, MulOpposite.unop_mul, MulOpposite.unop_op]
  have hAB' : 𝔸 * 𝔹 = blockOp (fun a => m (κ a)) hN P := cableMat_mul_cableMat_transpose m κ hN A B
  rw [← hAB', Function.comp_assoc, ← hκdef, ← hBA', Matrix.mul_assoc 𝔹 𝔸,
    ← Matrix.mul_assoc 𝔸, ← hG'def, ← hcS]
  calc _ = ((𝔸 * (powOp G' : Matrix (Fin n → σ) (Fin n → σ) K) * wordOp cS w) * 𝔹).trace :=
        Matrix.trace_mul_comm _ _
    _ = ((powOp G : Matrix (Fin N → ι) (Fin N → ι) K) * ((braidOp c hc hybe N
          (Braid.cableBraid (fun a => m (κ a)) hN w (Equiv.refl _))).unop * 𝔸) * 𝔹).trace := by
      rw [← hG, Matrix.mul_assoc (powOp G) 𝔸, ← hT]
    _ = _ := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc]
      rfl

end QuantumInvariant
