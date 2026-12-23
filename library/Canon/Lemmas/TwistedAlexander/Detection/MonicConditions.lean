/-
Monic twisted Alexander polynomials of full breadth make the edge inclusions isomorphisms on the
homology of finite covers.
-/
import Canon.Lemmas.TwistedAlexander.Detection.CocycleObstruction
import Canon.Lemmas.TwistedAlexander.Detection.Pencil
import Canon.Lemmas.TwistedAlexander.Detection.PresentedHomology
import Canon.Lemmas.TwistedAlexander.Detection.Prosolvable
import Canon.Lemmas.TwistedAlexander.Detection.TreeHomology
import Mathlib.GroupTheory.Schreier

/-!
# Monic polynomials of full breadth and the conditions at finite quotients

Let a group `π` act on a tree with one orbit of edges and one of vertices, let `A` be the
stabiliser of an edge, `B` that of its first end, `τ` carry the first end to the second, let
`φ τ = 1` and `φ B = 0`.  Let `α : π → G` be onto a finite group and `L` its kernel on `B`.  If the
abelianisation of `L ∩ A` is free of rank `c`, the twisted module is presented by a pencil
`(t X + Y | W)` with `[G : α B] c` columns in `X` and `Y`.  So an order of breadth `[G : α B] c`
with unit top coefficient gives the two conditions of
`TwistedAlexanderB.bijective_comp_of_isSolvable` at `L` for the inclusion of `A`, and one with
unit bottom coefficient gives them for `a ↦ τ⁻¹ a τ` (Friedl–Vidussi, Proposition 3.2).

* `TwistedAlexanderB.Detection.conditions_of_isMonic`: the two conclusions.
* `TwistedAlexanderB.Detection.map_eq_map_of_isOrderB`: edge and vertex groups have one image.
* `TwistedAlexanderB.Detection.map_ker_eq_map_stabilizer`: the image of the kernel of `φ`.
-/

noncomputable section

open Finsupp MulAction
open scoped LaurentPolynomial

namespace TwistedAlexanderB.Detection

/-! ### Chains of an edge -/

section Chains

variable {k π M : Type} [CommRing k] [Group π] [AddCommGroup M] [Module k M]
  (ρ : Representation k π M) {A B : Subgroup π} (D : EdgeData A B)

private theorem bd₁_edgeDiff (z : A →₀ M) :
    bd₁ (ρ.comp B.subtype) (edgeDiff ρ D z) =
      ρ D.τ⁻¹ (bd₁ (ρ.comp A.subtype) z) - bd₁ (ρ.comp A.subtype) z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]; abel
  | single a m =>
    rw [edgeDiff_single, map_sub, bd₁_single, bd₁_single, bd₁_single, map_sub]
    simp [EdgeData.conjHom, mul_assoc]

private theorem edgeDiff_bd₂_mem (c : A × A →₀ M) :
    edgeDiff ρ D (bd₂ (ρ.comp A.subtype) c) ∈ LinearMap.range (bd₂ (ρ.comp B.subtype)) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add]; exact Submodule.add_mem _ ha hb
  | single p m =>
    obtain ⟨g, h⟩ := p
    refine ⟨single (D.conjHom g, D.conjHom h) (ρ D.τ⁻¹ m) -
      single (Subgroup.inclusion D.le g, Subgroup.inclusion D.le h) m, ?_⟩
    rw [map_sub, bd₂_single, bd₂_single, bd₂_single, map_add, map_sub, edgeDiff_single,
      edgeDiff_single, edgeDiff_single]
    have h1 : ρ D.τ⁻¹ ((ρ.comp A.subtype) g⁻¹ m) =
        (ρ.comp B.subtype) (D.conjHom g)⁻¹ (ρ D.τ⁻¹ m) := by
      simp [EdgeData.conjHom, mul_assoc]
    have h2 : (ρ.comp B.subtype) (Subgroup.inclusion D.le g)⁻¹ m =
        (ρ.comp A.subtype) g⁻¹ m := by
      simp
    rw [h1, h2, map_mul, map_mul]
    abel

end Chains

/-! ### Groups and coordinates -/

variable {π G : Type} [Group π] [Group G] (φ : π →* Multiplicative ℤ) (α : π →* G)

private theorem exists_imageSection (R : Subgroup G) [R.Normal] {S : Subgroup π}
    [MulAction S G] (hsmul : ∀ (g : S) (x : G), g • x = α g * x) (hS : S.map α = R) :
    ∃ o : OrbitSection G (α.comp S.subtype).ker, ∀ x, o.rep x = Quotient.out (x : G ⧸ R) := by
  classical
  let rep : G → G := fun x => Quotient.out (x : G ⧸ R)
  have hrep : ∀ x, ((rep x : G) : G ⧸ R) = x := fun x => QuotientGroup.out_eq' _
  have hmem : ∀ x, x * (rep x)⁻¹ ∈ R := fun x => by
    refine Subgroup.Normal.mem_comm inferInstance ?_
    rw [← QuotientGroup.eq, hrep]
  have hex : ∀ x, ∃ g : S, α g = x * (rep x)⁻¹ := fun x => by
    obtain ⟨g, hg, hgx⟩ := Subgroup.mem_map.1 (hS ▸ hmem x)
    exact ⟨⟨g, hg⟩, hgx⟩
  choose σ hσ using hex
  refine ⟨{ rep := rep
            carry := fun x => if x = rep x then 1 else σ x
            carry_smul := fun x => ?_
            rep_smul := fun g x => ?_
            carry_rep := fun x => ?_
            mem_of_smul := fun g x hgx => ?_
            smul_of_mem := fun g hg x => ?_ }, fun _ => rfl⟩
  · split_ifs with h
    · rw [one_smul, ← h]
    · rw [hsmul, hσ, inv_mul_cancel_right]
  · refine congrArg Quotient.out ?_
    rw [hsmul, QuotientGroup.mk_mul,
      (QuotientGroup.eq_one_iff _).2 (hS ▸ Subgroup.mem_map_of_mem α g.2), one_mul]
  · exact if_pos (congrArg Quotient.out (hrep x)).symm
  · rw [hsmul, mul_eq_right] at hgx
    exact hgx
  · rw [hsmul, show α g = 1 from hg, one_mul]

private theorem permRep_one_eq {S : Subgroup π} [MulAction S G]
    (hsmul : ∀ (g : S) (x : G), g • x = α g * x) (hS : S ≤ φ.ker) :
    permRep (1 : Representation ℤ[T;T⁻¹] S ℤ[T;T⁻¹]) G =
      (regularRep ℤ φ α).comp S.subtype := by
  refine MonoidHom.ext fun g => Finsupp.lhom_ext fun x c => ?_
  rw [permRep_single, MonoidHom.comp_apply, Subgroup.coe_subtype, regularRep_single,
    MonoidHom.mem_ker.1 (hS g.2), toAdd_one, LaurentPolynomial.T_zero, one_mul, hsmul]
  rfl

/-- `H₀(A) → H₀(B)` of the edge is injective, as no non-zero function on the orbits is moved to
a multiple of itself by a power of `t`. -/
private theorem mem_range_bd₁_of_shift [Finite G] {A B : Subgroup π} (R : Subgroup G) [R.Normal]
    (hRA : A.map α = R) (hRB : B.map α = R) (hA : A ≤ φ.ker) (hB : B ≤ φ.ker) (τ : π)
    (hτ : φ τ = Multiplicative.ofAdd 1) (m : G →₀ ℤ[T;T⁻¹])
    (hm : regularRep ℤ φ α τ⁻¹ m - m ∈
      LinearMap.range (bd₁ ((regularRep ℤ φ α).comp B.subtype))) :
    m ∈ LinearMap.range (bd₁ ((regularRep ℤ φ α).comp A.subtype)) := by
  classical
  let _ : MulAction A G := MulAction.compHom G (α.comp A.subtype)
  let _ : MulAction B G := MulAction.compHom G (α.comp B.subtype)
  obtain ⟨oA, hoA⟩ := exists_imageSection α R (S := A) (fun _ _ => rfl) hRA
  obtain ⟨oB, hoB⟩ := exists_imageSection α R (S := B) (fun _ _ => rfl) hRB
  let θA := oA.θ₀ (1 : Representation ℤ[T;T⁻¹] A ℤ[T;T⁻¹])
  let θB := oB.θ₀ (1 : Representation ℤ[T;T⁻¹] B ℤ[T;T⁻¹])
  have hsum : ∀ n x, θB n x = θA n x := fun n x => by
    induction n using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | single y c =>
      simp only [θA, θB, OrbitSection.θ₀_single, hoA, hoB, MonoidHom.one_apply,
        Module.End.one_apply]
  obtain ⟨w, hw⟩ := hm
  have h0 : θB (regularRep ℤ φ α τ⁻¹ m) = θB m := by
    rw [← sub_eq_zero, ← map_sub, ← hw, ← permRep_one_eq φ α (fun _ _ => rfl) hB, ← OrbitSection.bd₁_θ₁]
    refine Finsupp.ext fun x => ?_
    rw [mapRange.linearMap_apply, mapRange_apply]
    exact bd₁_one _
  have hshift : ∀ n x, θB (regularRep ℤ φ α τ⁻¹ n) (Quotient.out ((α τ⁻¹ * x : G) : G ⧸ R)) =
      LaurentPolynomial.T (-1) * θB n (Quotient.out (x : G ⧸ R)) := fun n x => by
    induction n using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, Finsupp.add_apply, mul_add, ha, hb]
    | single y c =>
      simp only [θB, regularRep_single, OrbitSection.θ₀_single, hoB, MonoidHom.one_apply,
        Module.End.one_apply, single_apply, Quotient.out_inj, QuotientGroup.mk_mul,
        map_inv φ, hτ, toAdd_inv, toAdd_ofAdd]
      split_ifs with h₁ h₂ h₂
      exacts [rfl, absurd (mul_left_cancel (G := G ⧸ R) (a := (α τ⁻¹ : G ⧸ R)) h₁) h₂,
        absurd (congrArg (fun z : G ⧸ R => (α τ⁻¹ : G ⧸ R) * z) h₂) h₁, (mul_zero _).symm]
  let u : G →₀ ℤ[T;T⁻¹] := Finsupp.equivFunOnFinite.symm fun x => θB m (Quotient.out (x : G ⧸ R))
  have hu : u = 0 := eq_zero_of_apply_mul_eq_T_mul u (α τ⁻¹) (n := -1) (by decide) fun x => by
    simp only [u, Finsupp.coe_equivFunOnFinite_symm]
    rw [← hshift, h0]
  have hzero : θA m = 0 := by
    refine Finsupp.ext fun x => ?_
    have key : ∀ n, θA n x ≠ 0 → Quotient.out (x : G ⧸ R) = x := by
      intro n hn
      by_contra hx
      refine hn ?_
      induction n using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb =>
        rw [map_add, Finsupp.add_apply]
        by_cases h : θA a x = 0
        · by_cases h' : θA b x = 0
          · rw [h, h', add_zero]
          · exact absurd (hb h') h'
        · exact absurd (ha h) h
      | single y c =>
        simp only [θA, OrbitSection.θ₀_single, hoA, MonoidHom.one_apply, Module.End.one_apply]
        rw [single_eq_of_ne]
        intro h
        exact hx (by rw [h, QuotientGroup.out_eq'])
    by_contra hx
    have h1 := DFunLike.congr_fun hu x
    simp only [u, Finsupp.coe_equivFunOnFinite_symm, Finsupp.coe_zero, Pi.zero_apply] at h1
    rw [key m hx, hsum] at h1
    exact hx h1
  have h := oA.θ₀_homotopy (1 : Representation ℤ[T;T⁻¹] A ℤ[T;T⁻¹]) m
  rw [show oA.θ₀ _ m = 0 from hzero, permRep_one_eq φ α (fun _ _ => rfl) hA] at h
  exact ⟨-oA.homotopy₀ (k := ℤ[T;T⁻¹]) m, by rw [map_neg]; exact neg_eq_of_add_eq_zero_left h.symm⟩

/-- The block monomial matrix with the block `h ω` at the place `(σ ω, ω)`. -/
private def blocks {Ω ι J : Type*} [DecidableEq Ω] (σ : Ω → Ω) (h : Ω → Matrix ι J ℤ) :
    Matrix (Ω × ι) (Ω × J) ℤ :=
  Matrix.of fun p p' => if p.1 = σ p'.1 then h p'.1 p.2 p'.2 else 0

/-- Vectors over the Laurent polynomials as tuples of classes modulo the relations. -/
private def classes {Ω ι κ : Type*} [Fintype κ] (W : Matrix ι κ ℤ) :
    (Ω × ι → ℤ[T;T⁻¹]) →ₗ[ℤ[T;T⁻¹]] (Ω → (ι → ℤ[T;T⁻¹]) ⧸ relations ℤ[T;T⁻¹] W) :=
  LinearMap.pi fun ω => (relations ℤ[T;T⁻¹] W).mkQ ∘ₗ
    LinearMap.funLeft ℤ[T;T⁻¹] ℤ[T;T⁻¹] fun i => (ω, i)

private theorem classes_blocks_single {Ω ι κ J : Type*} [DecidableEq Ω] [Fintype Ω] [Fintype J]
    [DecidableEq J] [Fintype κ] (W : Matrix ι κ ℤ) (σ : Ω → Ω) (h : Ω → Matrix ι J ℤ)
    (ω : Ω) (j : J) :
    classes W (((blocks σ h).map fun n : ℤ => (n : ℤ[T;T⁻¹])).mulVec (Pi.single (ω, j) 1)) =
      Pi.single (σ ω) (Submodule.Quotient.mk (castVec ℤ[T;T⁻¹] fun i => h ω i j)) := by
  funext ω'
  rcases eq_or_ne ω' (σ ω) with rfl | hne
  · rw [Pi.single_eq_same]
    refine congrArg Submodule.Quotient.mk (funext fun i => ?_)
    simp [blocks, castVec, LinearMap.funLeft_apply]
  · rw [Pi.single_eq_of_ne hne]
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    convert Submodule.zero_mem _ using 1
    funext i
    simp [blocks, LinearMap.funLeft_apply, hne]

private theorem exists_mulVec_eq_of_classes_eq_zero {Ω ι κ : Type*} [DecidableEq Ω] [Fintype Ω]
    [Fintype κ] (W : Matrix ι κ ℤ) {v : Ω × ι → ℤ[T;T⁻¹]} (hv : classes W v = 0) :
    ∃ w, ((blocks id fun _ : Ω => W).map fun n : ℤ => (n : ℤ[T;T⁻¹])).mulVec w = v := by
  have h : ∀ ω, ∃ w, (W.map fun n : ℤ => (n : ℤ[T;T⁻¹])).mulVec w = fun i => v (ω, i) :=
    fun ω => (Submodule.Quotient.mk_eq_zero _).1 (congrFun hv ω)
  choose w hw using h
  refine ⟨fun p => w p.1 p.2, funext fun p => ?_⟩
  rw [← congrFun (hw p.1) p.2]
  simp [blocks, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, apply_ite, ite_mul]

private theorem classes_mulVec_blocks_id {Ω ι κ : Type*} [DecidableEq Ω] [Fintype Ω] [Fintype κ]
    (W : Matrix ι κ ℤ) (w : Ω × κ → ℤ[T;T⁻¹]) :
    classes W (((blocks id fun _ : Ω => W).map fun n : ℤ => (n : ℤ[T;T⁻¹])).mulVec w) = 0 := by
  funext ω
  refine (Submodule.Quotient.mk_eq_zero _).2 ⟨fun j => w (ω, j), funext fun i => ?_⟩
  simp [blocks, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, LinearMap.funLeft_apply,
    apply_ite, ite_mul]

/-- The pencil over the Laurent polynomials on a vector. -/
private theorem pencil_map_mulVec {S B' W' : Type*} [Fintype B'] [Fintype W']
    (X Y : Matrix S B' ℤ) (W : Matrix S W' ℤ) (v : B' ⊕ W' → ℤ[T;T⁻¹]) :
    ((pencil X Y W).map Polynomial.toLaurent).mulVec v =
      (LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) •
          (X.map fun n : ℤ => (n : ℤ[T;T⁻¹])).mulVec (v ∘ Sum.inl) +
        (Y.map fun n : ℤ => (n : ℤ[T;T⁻¹])).mulVec (v ∘ Sum.inl) +
        (W.map fun n : ℤ => (n : ℤ[T;T⁻¹])).mulVec (v ∘ Sum.inr) := by
  have h : (pencil X Y W).map Polynomial.toLaurent =
      Matrix.fromCols ((LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) •
          (X.map fun n : ℤ => (n : ℤ[T;T⁻¹])) +
        Y.map fun n : ℤ => (n : ℤ[T;T⁻¹])) (W.map fun n : ℤ => (n : ℤ[T;T⁻¹])) := by
    refine Matrix.ext fun i j => ?_
    rcases j with j | j <;> simp [pencil]
  rw [h]
  conv_lhs => rw [← Sum.elim_comp_inl_inr v]
  rw [Matrix.fromCols_mulVec_sumElim, Matrix.add_mulVec, Matrix.smul_mulVec]

/-- The conditions at a kernel from a bijection onto its abelianisation. -/
private theorem conditions_of_bijective_sum {A' B' : Type} [Group A'] [Group B'] (f : A' →* B')
    (L : Subgroup B') [L.Normal] {J : Type} [Fintype J] [DecidableEq J] {K : Subgroup A'}
    (hK : L.comap f = K) (e : Additive (Abelianization K) ≃+ (J → ℤ)) (a : J → K)
    (ha : ∀ j, e (Additive.ofMul (Abelianization.of (a j))) = Pi.single j 1)
    (x : J → L) (hx : ∀ j, (x j : B') = f (a j)) (hsup : f.range ⊔ L = ⊤)
    (hbij : Function.Bijective fun v : J → ℤ =>
      ∑ j, v j • Additive.ofMul (Abelianization.of (x j))) :
    f.range ⊔ ⁅L, L⁆ = ⊤ ∧ ⁅L, L⁆.comap f ≤ ⁅L.comap f, L.comap f⁆ := by
  subst hK
  refine (f.sup_commutator_eq_top_and_comap_le_iff L).2 ⟨hsup, ?_⟩
  let Φ : Additive (Abelianization (L.comap f)) →+ Additive (Abelianization L) :=
    MonoidHom.toAdditive (Abelianization.map (f.subgroupComap L))
  have h : ∀ v, Φ (e.symm v) = ∑ j, v j • Additive.ofMul (Abelianization.of (x j)) := by
    intro v
    conv_lhs => rw [pi_eq_sum_univ' v]
    simp only [map_sum, map_zsmul]
    refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
    rw [← ha j, AddEquiv.symm_apply_apply]
    exact congrArg (fun y => Additive.ofMul (Abelianization.of y))
      (Subtype.ext (hx j).symm : f.subgroupComap L (a j) = x j)
  have hΦ : Function.Bijective Φ := by
    rw [← Function.Bijective.of_comp_iff (f := Φ) e.symm.bijective]
    exact (funext h : Φ ∘ e.symm = _) ▸ hbij
  exact hΦ

/-! ### The theorem -/

variable {V E : Type} [MulAction π V] [MulAction π E] (s t : E → V) {A B : Subgroup π}
  (D : EdgeData A B)
  (hs : ∀ (g : π) e, s (g • e) = g • s e) (ht : ∀ (g : π) e, t (g • e) = g • t e)
  (hpot : ∀ (C : Type) [AddCommGroup C] (F : E → C), ∃ P : V → C, ∀ e, P (t e) - P (s e) = F e)
  (hconn : ∀ U : Set V, (∀ e, s e ∈ U ↔ t e ∈ U) → ∀ v ∈ U, ∀ w, w ∈ U)
  (hV : ∀ v w : V, ∃ g : π, g • v = w) (hE : ∀ e f : E, ∃ g : π, g • e = f)
  (e₀ : E) (hA : A = stabilizer π e₀) (hB : B = stabilizer π (s e₀))
  (hτ : D.τ • s e₀ = t e₀) (hφτ : φ D.τ = Multiplicative.ofAdd 1) (hφB : B ≤ φ.ker)

include hs ht hconn hE hB hτ in
omit [Group G] in
/-- The vertex group and `τ` generate. -/
private theorem sup_zpowers_eq_top : B ⊔ Subgroup.zpowers D.τ = ⊤ := by
  set H := B ⊔ Subgroup.zpowers D.τ
  have hmem : ∀ g : π, (∃ h ∈ H, h • s e₀ = g • s e₀) ↔ g ∈ H := fun g => by
    refine ⟨fun ⟨h, hh, heq⟩ => ?_, fun hg => ⟨g, hg, rfl⟩⟩
    have h1 : h⁻¹ * g ∈ B := hB ▸ mem_stabilizer_iff.2 (by rw [mul_smul, ← heq, inv_smul_smul])
    simpa using H.mul_mem hh (Subgroup.mem_sup_left h1)
  have hτH : D.τ ∈ H := Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
  refine (Subgroup.eq_top_iff' H).2 fun g => (hmem g).1 ?_
  refine hconn {v | ∃ h ∈ H, h • s e₀ = v} (fun e => ?_) (s e₀) ⟨1, one_mem H, one_smul _ _⟩ _
  obtain ⟨u, rfl⟩ := hE e₀ e
  rw [hs, ht, ← hτ, ← mul_smul]
  exact (hmem u).trans ((Subgroup.mul_mem_cancel_right H hτH).symm.trans (hmem _).symm)

include hs ht hconn hE hB hτ in
private theorem normal_map_stabilizer [Finite G] (hα : Function.Surjective α)
    (hR : A.map α = B.map α) : (B.map α).Normal := by
  refine Subgroup.normalizer_eq_top_iff.1 ((Subgroup.eq_top_iff' _).2 fun x => ?_)
  obtain ⟨g, rfl⟩ := hα x
  have hle : B ⊔ Subgroup.zpowers D.τ ≤ (Subgroup.normalizer (B.map α : Set G)).comap α := by
    refine sup_le (fun b hb => Subgroup.le_normalizer (Subgroup.mem_map_of_mem α hb))
      (Subgroup.zpowers_le.2 ?_)
    rw [Subgroup.mem_comap, ← Subgroup.inv_mem_iff, Subgroup.mem_normalizer_iff]
    let f : G →* G := (MulAut.conj (α D.τ)⁻¹).toMonoidHom
    have hmap : (B.map α).map f = B.map α := by
      refine Subgroup.eq_of_le_of_card_ge ?_ (le_of_eq ?_)
      · rintro _ ⟨y, hy, rfl⟩
        obtain ⟨a, ha, rfl⟩ := Subgroup.mem_map.1 (hR.ge hy)
        exact Subgroup.mem_map.2 ⟨D.τ⁻¹ * a * D.τ, D.conj_mem a ha, by simp [f]⟩
      · exact Nat.card_congr (Subgroup.equivMapOfInjective _ f
          (MulEquiv.injective (MulAut.conj (α D.τ)⁻¹))).toEquiv
    intro y
    constructor
    · intro hy
      exact hmap.le (Subgroup.mem_map.2 ⟨y, hy, rfl⟩)
    · intro hy
      obtain ⟨z, hz, hzy⟩ := Subgroup.mem_map.1 (hmap.ge hy)
      rwa [← MulEquiv.injective (MulAut.conj (α D.τ)⁻¹) (show _ = f y from hzy)]
  exact hle ((sup_zpowers_eq_top s t D hs ht hconn hE e₀ hB hτ).ge (Subgroup.mem_top g))

include hs ht hconn hE hB hτ hφτ hφB in
/-- **The image of the kernel of `φ`** is that of the vertex group, when this is also the
image of the edge group. -/
theorem map_ker_eq_map_stabilizer [Finite G] (hα : Function.Surjective α)
    (hR : A.map α = B.map α) : φ.ker.map α = B.map α := by
  have hN := normal_map_stabilizer α s t D hs ht hconn hE e₀ hB hτ hα hR
  refine le_antisymm ?_ (Subgroup.map_mono hφB)
  rintro _ ⟨g, hg, rfl⟩
  let c : π →* G ⧸ B.map α := (QuotientGroup.mk' _).comp α
  let d : π →* G ⧸ B.map α := (zpowersHom _ (c D.τ)).comp φ
  have hle : B ⊔ Subgroup.zpowers D.τ ≤ c.eqLocus d := by
    refine sup_le (fun b hb => ?_) (Subgroup.zpowers_le.2 ?_)
    · show c b = d b
      rw [show c b = 1 from (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_map_of_mem α hb)]
      simp [d, MonoidHom.mem_ker.1 (hφB hb)]
    · show c D.τ = d D.τ
      simp [d, hφτ]
  have h : c g = d g := hle ((sup_zpowers_eq_top s t D hs ht hconn hE e₀ hB hτ).ge
    (Subgroup.mem_top g))
  have hd : d g = 1 := by simp [d, MonoidHom.mem_ker.1 hg]
  exact (QuotientGroup.eq_one_iff _).1 (h.trans hd)

/-! ### The presentation -/

section Presentation

variable [MulAction A G] [MulAction B G]

omit [MulAction A G] in
/-- The coordinates of the two maps of an edge. -/
private theorem coordinates_edgeDiff_gens {ι κ : Type*} [Fintype κ]
    {R : Subgroup G} [R.Normal] [Fintype (G ⧸ R)] [DecidableEq (G ⧸ R)]
    (hφτ : φ D.τ = Multiplicative.ofAdd 1)
    (oB : OrbitSection G (α.comp B.subtype).ker)
    (hoB : ∀ x, oB.rep x = Quotient.out (x : G ⧸ R))
    (W : Matrix ι κ ℤ) (q : (ι → ℤ) →+ Additive (Abelianization (α.comp B.subtype).ker))
    (ψ : ((α.comp B.subtype).ker →₀ ℤ[T;T⁻¹]) →ₗ[ℤ[T;T⁻¹]]
      (ι → ℤ[T;T⁻¹]) ⧸ relations ℤ[T;T⁻¹] W)
    (hψ : ∀ (l : (α.comp B.subtype).ker) (v : ι → ℤ),
      q v = Additive.ofMul (Abelianization.of l) → ∀ c, ψ (single l c) =
        c • Submodule.Quotient.mk (castVec ℤ[T;T⁻¹] v))
    {c : ℕ} (a : Fin c → (α.comp A.subtype).ker) (P : Matrix ι (Fin c) ℤ)
    (hP : ∀ j, q (fun i => P i j) = Additive.ofMul (Abelianization.of
      (oB.loop (Subgroup.inclusion D.le (a j : A)) (Quotient.out (1 : G ⧸ R)))))
    (hloop : ∀ (ω : G ⧸ R) j,
      oB.loop (Subgroup.inclusion D.le (a j : A)) (Quotient.out ω) =
        oB.loop (Subgroup.inclusion D.le (a j : A)) (Quotient.out (1 : G ⧸ R)))
    (Y : G ⧸ R → Matrix ι (Fin c) ℤ)
    (hY : ∀ ω j, q (fun i => Y ω i j) = Additive.ofMul (Abelianization.of
      (oB.loop (D.conjHom (a j : A)) (α D.τ⁻¹ * Quotient.out ω))))
    (u : (G ⧸ R) × Fin c → ℤ[T;T⁻¹]) :
    (LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) • coordinates oB W ψ Quotient.out
        (edgeDiff (regularRep ℤ φ α) D (gens Quotient.out a u)) =
      classes W ((LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) •
          ((blocks id fun _ : G ⧸ R => -P).map fun n : ℤ => (n : ℤ[T;T⁻¹])).mulVec u +
        ((blocks (fun ω => (α D.τ⁻¹ : G ⧸ R) * ω) Y).map fun n : ℤ => (n : ℤ[T;T⁻¹])).mulVec u) := by
  classical
  have key : ∀ (p : (G ⧸ R) × Fin c),
      (LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) • coordinates oB W ψ Quotient.out
          (edgeDiff (regularRep ℤ φ α) D (gens Quotient.out a (Pi.single p 1))) =
        classes W ((LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) •
            ((blocks id fun _ : G ⧸ R => -P).map fun n : ℤ => (n : ℤ[T;T⁻¹])).mulVec
              (Pi.single p 1) +
          ((blocks (fun ω => (α D.τ⁻¹ : G ⧸ R) * ω) Y).map fun n : ℤ => (n : ℤ[T;T⁻¹])).mulVec
              (Pi.single p 1)) := by
    rintro ⟨ω, j⟩
    have hinj : Function.Injective (Quotient.out : G ⧸ R → G) := Quotient.out_injective
    have h1 := coordinates_single oB W ψ (Quotient.out : G ⧸ R → G) hinj
      (g := D.conjHom (a j : A)) (x := α D.τ⁻¹ * Quotient.out ω)
      (ω := (α D.τ⁻¹ : G ⧸ R) * ω) (c := LaurentPolynomial.T (-1))
      (by rw [hoB, QuotientGroup.mk_mul, QuotientGroup.out_eq'])
      (hψ _ _ (hY ω j) _)
    have h2 := coordinates_single oB W ψ (Quotient.out : G ⧸ R → G) hinj
      (g := Subgroup.inclusion D.le (a j : A)) (x := Quotient.out ω) (ω := ω)
      (c := (1 : ℤ[T;T⁻¹]))
      (by rw [hoB, QuotientGroup.out_eq'])
      (hψ _ _ ((hP j).trans (by rw [hloop ω j])) _)
    have hsub : ∀ z z' : B →₀ G →₀ ℤ[T;T⁻¹],
        coordinates oB W ψ (Quotient.out : G ⧸ R → G) (z - z') =
          coordinates oB W ψ Quotient.out z - coordinates oB W ψ Quotient.out z' :=
      fun z z' => LinearMap.map_sub _ z z'
    rw [map_add, map_smul, classes_blocks_single, classes_blocks_single, gens,
      Fintype.linearCombination_apply_single, one_smul, edgeDiff_single, regularRep_single,
      map_inv φ, hφτ, toAdd_inv, toAdd_ofAdd, mul_one, hsub, h1, h2, smul_sub,
      ← Pi.single_smul, ← Pi.single_smul, ← Pi.single_smul, smul_smul, ← LaurentPolynomial.T_add]
    simp only [add_neg_cancel, LaurentPolynomial.T_zero, one_smul, id_eq]
    rw [show (fun i => (-P : Matrix ι (Fin c) ℤ) i j) = -(fun i => P i j) from rfl, map_neg, Submodule.Quotient.mk_neg,
      smul_neg, Pi.single_neg]
    abel
  let lhs := (LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) •
    (coordinates oB W ψ (Quotient.out : G ⧸ R → G) ∘ₗ
      edgeDiff (regularRep ℤ φ α) D ∘ₗ gens (Quotient.out : G ⧸ R → G) a)
  let rhs := classes W ∘ₗ ((LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) •
      ((blocks id fun _ : G ⧸ R => -P).map fun n : ℤ => (n : ℤ[T;T⁻¹])).mulVecLin +
    ((blocks (fun ω => (α D.τ⁻¹ : G ⧸ R) * ω) Y).map fun n : ℤ => (n : ℤ[T;T⁻¹])).mulVecLin)
  have h : lhs = rhs := LinearMap.pi_ext fun p c => by
    rw [show (Pi.single p c : (G ⧸ R) × Fin _ → ℤ[T;T⁻¹]) = c • Pi.single p 1 by
      rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, map_smul]
    exact congrArg (c • ·) (key p)
  exact LinearMap.congr_fun h u

/-- The presentation of the twisted module. -/
private theorem exists_presentation_map {ι κ κ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [Fintype κ'] {R : Subgroup G} [R.Normal] [Fintype (G ⧸ R)] [DecidableEq (G ⧸ R)]
    (hactA : ∀ (g : A) (x : G), g • x = α g * x) (hactB : ∀ (g : B) (x : G), g • x = α g * x)
    (hA' : A ≤ φ.ker) (hB' : B ≤ φ.ker)
    (hMV₁ : ∀ z, bd₁ (regularRep ℤ φ α) z = 0 →
      ∃ x, bd₁ ((regularRep ℤ φ α).comp B.subtype) x = 0 ∧
        lmapDomain (G →₀ ℤ[T;T⁻¹]) ℤ[T;T⁻¹] Subtype.val x - z ∈ LinearMap.range (bd₂ (regularRep ℤ φ α)))
    (hMV₂ : ∀ x, bd₁ ((regularRep ℤ φ α).comp B.subtype) x = 0 →
      lmapDomain (G →₀ ℤ[T;T⁻¹]) ℤ[T;T⁻¹] Subtype.val x ∈ LinearMap.range (bd₂ (regularRep ℤ φ α)) →
      ∃ w, bd₁ ((regularRep ℤ φ α).comp A.subtype) w = 0 ∧
        x - edgeDiff (regularRep ℤ φ α) D w ∈
          LinearMap.range (bd₂ ((regularRep ℤ φ α).comp B.subtype)))
    (oA : OrbitSection G (α.comp A.subtype).ker)
    (hoA : ∀ x, oA.rep x = Quotient.out (x : G ⧸ R))
    (oB : OrbitSection G (α.comp B.subtype).ker)
    (hoB : ∀ x, oB.rep x = Quotient.out (x : G ⧸ R))
    (W : Matrix ι κ ℤ)
    (ψ : ((α.comp B.subtype).ker →₀ ℤ[T;T⁻¹]) →ₗ[ℤ[T;T⁻¹]]
      (ι → ℤ[T;T⁻¹]) ⧸ relations ℤ[T;T⁻¹] W)
    (hψbd : ∀ c, ψ (bd₂ (1 : Representation ℤ[T;T⁻¹] (α.comp B.subtype).ker ℤ[T;T⁻¹]) c) = 0)
    (hψker : ∀ z, ψ z = 0 →
      z ∈ LinearMap.range (bd₂ (1 : Representation ℤ[T;T⁻¹] (α.comp B.subtype).ker ℤ[T;T⁻¹])))
    (l : ι → (α.comp B.subtype).ker)
    (hl : ∀ i, ψ (single (l i) 1) = Submodule.Quotient.mk (Pi.single i 1))
    {c : ℕ} (WA : Matrix (Fin c) κ' ℤ)
    (ψA : ((α.comp A.subtype).ker →₀ ℤ[T;T⁻¹]) →ₗ[ℤ[T;T⁻¹]]
      (Fin c → ℤ[T;T⁻¹]) ⧸ relations ℤ[T;T⁻¹] WA)
    (hψA : ∀ z, ψA z = 0 →
      z ∈ LinearMap.range (bd₂ (1 : Representation ℤ[T;T⁻¹] (α.comp A.subtype).ker ℤ[T;T⁻¹])))
    (a : Fin c → (α.comp A.subtype).ker)
    (ha : ∀ j, ψA (single (a j) 1) = Submodule.Quotient.mk (Pi.single j 1))
    (X Y : Matrix ((G ⧸ R) × ι) ((G ⧸ R) × Fin c) ℤ)
    (hkey : ∀ u, (LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) • coordinates oB W ψ Quotient.out
        (edgeDiff (regularRep ℤ φ α) D (gens Quotient.out a u)) =
      classes W ((LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) •
          (X.map fun n : ℤ => (n : ℤ[T;T⁻¹])).mulVec u +
        (Y.map fun n : ℤ => (n : ℤ[T;T⁻¹])).mulVec u)) :
    ∃ p : ((G ⧸ R) × ι → ℤ[T;T⁻¹]) →ₗ[ℤ[T;T⁻¹]]
        groupHomology (Rep.of (regularRep ℤ φ α)) 1,
      Function.Surjective p ∧ LinearMap.ker p = LinearMap.range
        ((pencil X Y (blocks id fun _ : G ⧸ R => W)).map Polynomial.toLaurent).mulVecLin := by
  classical
  set ρ := regularRep ℤ φ α with hρ
  have hρA := permRep_one_eq φ α hactA hA'
  have hρB := permRep_one_eq φ α hactB hB'
  let xr : G ⧸ R → G := Quotient.out
  have hxr : Function.Injective xr := Quotient.out_injective
  have hrepA : ∀ ω, oA.rep (xr ω) = xr ω := fun ω => by rw [hoA, QuotientGroup.out_eq']
  have hrepB : ∀ ω, oB.rep (xr ω) = xr ω := fun ω => by rw [hoB, QuotientGroup.out_eq']
  have hfixA : ∀ g ∈ (α.comp A.subtype).ker, ∀ ω, g • xr ω = xr ω := fun g hg ω => by
    rw [hactA, show α g = 1 from hg, one_mul]
  have hfixB : ∀ g ∈ (α.comp B.subtype).ker, ∀ ω, g • xr ω = xr ω := fun g hg ω => by
    rw [hactB, show α g = 1 from hg, one_mul]
  -- vectors with the same classes give the same cycle up to a boundary
  have hB₂ : ∀ z v, bd₁ (ρ.comp B.subtype) z = 0 → coordinates oB W ψ xr z = classes W v →
      z - gens xr l v ∈ LinearMap.range (bd₂ (ρ.comp B.subtype)) := fun z v hz hzv => by
    rw [← hρB] at hz ⊢
    exact sub_gens_mem_of_coordinates oB W ψ xr l hxr hrepB (fun x => ⟨_, hoB x⟩) hfixB hψker
      hl hz fun ω => congrFun hzv ω
  have hA₂ : ∀ z, bd₁ (ρ.comp A.subtype) z = 0 →
      ∃ u, z - gens xr a u ∈ LinearMap.range (bd₂ (ρ.comp A.subtype)) := fun z hz => by
    choose u hu using fun ω =>
      Submodule.Quotient.mk_surjective _ (coordinates oA WA ψA xr z ω)
    rw [← hρA] at hz ⊢
    exact ⟨fun p => u p.1 p.2, sub_gens_mem_of_coordinates oA WA ψA xr a hxr hrepA
      (fun x => ⟨_, hoA x⟩) hfixA hψA ha hz fun ω => (hu ω).symm⟩
  have hgensA : ∀ u, bd₁ (ρ.comp A.subtype) (gens xr a u) = 0 := fun u => by
    rw [← hρA]; exact bd₁_gens xr a hfixA u
  have hgensB : ∀ v, bd₁ (ρ.comp B.subtype) (gens xr l v) = 0 := fun v => by
    rw [← hρB]; exact bd₁_gens xr l hfixB v
  have hcoord : ∀ v, coordinates oB W ψ xr (gens xr l v) = classes W v := fun v =>
    funext fun ω => coordinates_gens oB W ψ xr l hxr hrepB hl v ω
  have hcoord₂ : ∀ z, z ∈ LinearMap.range (bd₂ (ρ.comp B.subtype)) →
      coordinates oB W ψ xr z = 0 := by
    rintro _ ⟨z, rfl⟩
    rw [← hρB]
    exact coordinates_bd₂ oB W ψ xr hψbd z
  have hsub : ∀ z z', coordinates oB W ψ xr (z - z') =
      coordinates oB W ψ xr z - coordinates oB W ψ xr z' := fun z z' => LinearMap.map_sub _ z z'
  have hincl : ∀ z, z ∈ LinearMap.range (bd₂ (ρ.comp B.subtype)) →
      lmapDomain (G →₀ ℤ[T;T⁻¹]) ℤ[T;T⁻¹] Subtype.val z ∈ LinearMap.range (bd₂ ρ) := by
    rintro _ ⟨z, rfl⟩
    exact ⟨_, (bd₂_lmapDomain ρ B z).symm⟩
  have hlsub : ∀ z z' : B →₀ G →₀ ℤ[T;T⁻¹],
      lmapDomain (G →₀ ℤ[T;T⁻¹]) ℤ[T;T⁻¹] Subtype.val (z - z') =
        lmapDomain (G →₀ ℤ[T;T⁻¹]) ℤ[T;T⁻¹] (Subtype.val : B → π) z -
          lmapDomain (G →₀ ℤ[T;T⁻¹]) ℤ[T;T⁻¹] Subtype.val z' := fun z z' => by
    simp only [lmapDomain_apply]
    exact mapDomain_sub
  -- the map
  let chain : ((G ⧸ R) × ι → ℤ[T;T⁻¹]) →ₗ[ℤ[T;T⁻¹]] (π →₀ G →₀ ℤ[T;T⁻¹]) :=
    lmapDomain (G →₀ ℤ[T;T⁻¹]) ℤ[T;T⁻¹] Subtype.val ∘ₗ gens xr l
  have hcycle : ∀ v, chain v ∈ groupHomology.cycles₁ (Rep.of ρ) := fun v => by
    show bd₁ ρ (chain v) = 0
    rw [LinearMap.comp_apply, bd₁_lmapDomain, hgensB]
  let p : ((G ⧸ R) × ι → ℤ[T;T⁻¹]) →ₗ[ℤ[T;T⁻¹]] groupHomology (Rep.of ρ) 1 :=
    (groupHomology.H1π (Rep.of ρ)).hom ∘ₗ LinearMap.codRestrict _ chain hcycle
  have hp : ∀ v, p v = 0 ↔ chain v ∈ LinearMap.range (bd₂ ρ) := fun v =>
    groupHomology.H1π_eq_zero_iff _
  refine ⟨p, fun y => ?_, ?_⟩
  · induction y using groupHomology.H1_induction_on with | _ z => ?_
    obtain ⟨x, hx, hxz⟩ := hMV₁ z.1 z.2
    choose v hv using fun ω => Submodule.Quotient.mk_surjective _ (coordinates oB W ψ xr x ω)
    refine ⟨fun q => v q.1 q.2, (groupHomology.H1π_eq_iff _ _).2 ?_⟩
    have h := hincl _ (hB₂ x (fun q => v q.1 q.2) hx (funext fun ω => (hv ω).symm))
    have h' := Submodule.sub_mem _ hxz h
    rw [hlsub] at h'
    show chain _ - (z : π →₀ G →₀ ℤ[T;T⁻¹]) ∈ LinearMap.range (bd₂ ρ)
    rw [LinearMap.comp_apply]
    convert h' using 1
    abel
  ext v
  rw [LinearMap.mem_ker, hp, LinearMap.mem_range]
  constructor
  · intro hv
    obtain ⟨w, hw, hwv⟩ := hMV₂ _ (hgensB v) hv
    obtain ⟨u, hu⟩ := hA₂ w hw
    obtain ⟨d, hd⟩ := hu
    have h1 : gens xr l v - edgeDiff ρ D (gens xr a u) ∈
        LinearMap.range (bd₂ (ρ.comp B.subtype)) := by
      have h := Submodule.add_mem _ hwv (edgeDiff_bd₂_mem ρ D d)
      rwa [hd, map_sub, sub_add_sub_cancel] at h
    have h2 := hcoord₂ _ h1
    rw [hsub, hcoord, sub_eq_zero] at h2
    let u' : (G ⧸ R) × Fin c → ℤ[T;T⁻¹] := (LaurentPolynomial.T (-1) : ℤ[T;T⁻¹]) • u
    have h3 : classes W (v - ((LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) •
        (X.map fun n : ℤ => (n : ℤ[T;T⁻¹])).mulVec u' +
          (Y.map fun n : ℤ => (n : ℤ[T;T⁻¹])).mulVec u')) = 0 := by
      rw [LinearMap.map_sub, ← hkey, map_smul (gens _ _), map_smul (edgeDiff ρ D), map_smul,
        ← h2, smul_smul, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero,
        one_smul, sub_self]
    obtain ⟨y, hy⟩ := exists_mulVec_eq_of_classes_eq_zero W h3
    refine ⟨Sum.elim u' y, ?_⟩
    rw [Matrix.mulVecLin_apply, pencil_map_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, hy]
    abel
  · rintro ⟨w, rfl⟩
    set u := w ∘ Sum.inl
    set v := ((pencil X Y (blocks id fun _ : G ⧸ R => W)).map Polynomial.toLaurent).mulVecLin w
    have h1 : classes W v =
        (LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) •
          coordinates oB W ψ xr (edgeDiff ρ D (gens xr a u)) := by
      rw [show v = _ from pencil_map_mulVec X Y _ w, map_add, classes_mulVec_blocks_id, add_zero,
        hkey]
    set z := (LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) • edgeDiff ρ D (gens xr a u) with hz
    have hz₁ : bd₁ (ρ.comp B.subtype) z = 0 := by
      rw [hz, map_smul, bd₁_edgeDiff, hgensA, map_zero, sub_self, smul_zero]
    have h2 := hincl _ (hB₂ z v hz₁ (by rw [hz, map_smul, h1]))
    have h3 : lmapDomain (G →₀ ℤ[T;T⁻¹]) ℤ[T;T⁻¹] Subtype.val z ∈ LinearMap.range (bd₂ ρ) := by
      rw [hz, map_smul]
      exact Submodule.smul_mem _ _ (edgeDiff_mem_boundaries ρ D (hgensA u))
    rw [hlsub] at h2
    simpa [chain] using Submodule.sub_mem _ h3 h2

end Presentation

include hs ht hpot hconn hV hE hA hB hφB in
omit D in
/-- A non-zero order gives the edge and the vertex group the same image. -/
theorem map_eq_map_of_isOrderB [Finite G] {Δ : ℤ[T;T⁻¹]}
    (hΔ : Module.IsOrderB ℤ[T;T⁻¹] (groupHomology (Rep.of (regularRep ℤ φ α)) 1) Δ) (h0 : Δ ≠ 0) :
    A.map α = B.map α := by
  obtain ⟨r, hr, hann⟩ := hΔ.exists_ne_zero_forall_smul_eq_zero h0
  have hker : ∀ v : V, stabilizer π v ≤ φ.ker := fun v => by
    obtain ⟨g, rfl⟩ := hV (s e₀) v
    intro x hx
    have h1 : g⁻¹ * x * g ∈ φ.ker := hφB (hB ▸ mem_stabilizer_iff.2 (by
      rw [mul_smul, mul_smul, mem_stabilizer_iff.1 hx, inv_smul_smul]))
    simpa [MonoidHom.mem_ker, mul_comm] using h1
  rw [hA, hB]
  exact (map_stabilizer_eq_of_smul_eq_zero φ α s t hs ht (hpot _) hconn hV hE hker hr hann e₀).1

include hs ht hpot hconn hV hE hA hB hτ hφτ hφB in
/-- **Monic polynomials of full breadth give the conditions at the kernel** (Friedl–Vidussi,
Proposition 3.2): a unit top coefficient for the inclusion, a unit bottom coefficient for the
conjugated inclusion. -/
theorem conditions_of_isMonic [Finite G] [Group.FG B] (hα : Function.Surjective α)
    {Δ : ℤ[T;T⁻¹]}
    (hΔ : Module.IsOrderB ℤ[T;T⁻¹] (groupHomology (Rep.of (regularRep ℤ φ α)) 1) Δ)
    {c : ℕ} (e : Additive (Abelianization (α.comp A.subtype).ker) ≃+ (Fin c → ℤ))
    (hb : Δ.breadth = (((B.map α).index * c : ℕ) : WithBot ℕ)) :
    (Δ.IsMonic →
      (Subgroup.inclusion D.le).range ⊔ ⁅(α.comp B.subtype).ker, (α.comp B.subtype).ker⁆ = ⊤ ∧
        ⁅(α.comp B.subtype).ker, (α.comp B.subtype).ker⁆.comap (Subgroup.inclusion D.le) ≤
          ⁅(α.comp B.subtype).ker.comap (Subgroup.inclusion D.le),
            (α.comp B.subtype).ker.comap (Subgroup.inclusion D.le)⁆) ∧
    ((LaurentPolynomial.invert Δ).IsMonic →
      D.conjHom.range ⊔ ⁅(α.comp B.subtype).ker, (α.comp B.subtype).ker⁆ = ⊤ ∧
        ⁅(α.comp B.subtype).ker, (α.comp B.subtype).ker⁆.comap D.conjHom ≤
          ⁅(α.comp B.subtype).ker.comap D.conjHom, (α.comp B.subtype).ker.comap D.conjHom⁆) := by
  classical
  have hΔ0 : Δ ≠ 0 := by
    rintro rfl
    simp only [LaurentPolynomial.breadth, AddMonoidAlgebra.coeff_zero, support_zero,
      Finset.not_nonempty_empty] at hb
    exact WithBot.bot_ne_coe hb
  have hR := map_eq_map_of_isOrderB φ α s t hs ht hpot hconn hV hE e₀ hA hB hφB hΔ hΔ0
  have hN : (B.map α).Normal :=
    normal_map_stabilizer α s t D hs ht hconn hE e₀ hB hτ hα hR
  set R := B.map α with hRdef
  have hA' : A ≤ φ.ker := fun x hx => hφB (D.le hx)
  let _ : MulAction A G := MulAction.compHom G (α.comp A.subtype)
  let _ : MulAction B G := MulAction.compHom G (α.comp B.subtype)
  obtain ⟨oA, hoA⟩ := exists_imageSection α R (S := A) (fun _ _ => rfl) hR
  obtain ⟨oB, hoB⟩ := exists_imageSection α R (S := B) (fun _ _ => rfl) rfl
  let _ : Fintype (G ⧸ R) := Fintype.ofFinite _
  let LA := (α.comp A.subtype).ker
  let L := (α.comp B.subtype).ker
  -- presentations
  obtain ⟨m, n, W, q, hW, hq, hqker⟩ := exists_presentation L
  obtain ⟨ψ, hψbd, hψker, hψ⟩ := exists_coordinate (k := ℤ[T;T⁻¹]) W q hq hqker
  obtain ⟨ψA, -, hψA, hψAf⟩ := exists_coordinate (k := ℤ[T;T⁻¹])
    (0 : Matrix (Fin c) (Fin 0) ℤ) e.symm.toAddMonoidHom e.symm.surjective fun v =>
      ⟨fun h => ⟨0, by simpa using (e.symm.map_eq_zero_iff.1 h).symm⟩,
        fun ⟨w, hw⟩ => by simp [← hw]⟩
  choose a ha using fun j : Fin c => QuotientGroup.mk'_surjective (commutator LA)
    (Additive.toMul (e.symm (Pi.single j 1)))
  choose l hl using fun i : Fin m => QuotientGroup.mk'_surjective (commutator L)
    (Additive.toMul (q (Pi.single i 1)))
  have hea : ∀ j, e (Additive.ofMul (Abelianization.of (a j))) = Pi.single j 1 := fun j => by
    exact (congrArg e (congrArg Additive.ofMul (ha j))).trans (e.apply_symm_apply _)
  have hmemA : ∀ j, α ((a j : A) : π) = 1 := fun j => (a j).2
  choose Pc hPc using fun j : Fin c => hq (Additive.ofMul (Abelianization.of
    (oB.loop (Subgroup.inclusion D.le (a j : A)) (Quotient.out (1 : G ⧸ R)))))
  choose Yc hYc using fun (ω : G ⧸ R) (j : Fin c) => hq (Additive.ofMul (Abelianization.of
    (oB.loop (D.conjHom (a j : A)) (α D.τ⁻¹ * Quotient.out ω))))
  let P : Matrix (Fin m) (Fin c) ℤ := Matrix.of fun i j => Pc j i
  let Y : G ⧸ R → Matrix (Fin m) (Fin c) ℤ := fun ω => Matrix.of fun i j => Yc ω j i
  let σ : G ⧸ R → G ⧸ R := fun ω => (α D.τ⁻¹ : G ⧸ R) * ω
  have hloop : ∀ (ω : G ⧸ R) j, oB.loop (Subgroup.inclusion D.le (a j : A)) (Quotient.out ω) =
      ⟨Subgroup.inclusion D.le (a j : A), hmemA j⟩ := fun ω j => by
    have h := oB.loop_rep ⟨Subgroup.inclusion D.le (a j : A), hmemA j⟩ (Quotient.out ω)
    simpa [hoB, QuotientGroup.out_eq'] using h
  obtain ⟨p, hp, hkerp⟩ := exists_presentation_map φ α D (fun _ _ => rfl) (fun _ _ => rfl) hA' hφB
    (fun z hz => exists_cycle_of_tree _ D s t hs ht (hpot ℤ) hconn hV hE e₀ hA hB hτ
      (mem_range_bd₁_of_shift φ α R hR rfl hA' hφB D.τ hφτ) hz)
    (fun x hx hbd => exists_edgeChain_of_tree _ D s t hs ht (hpot ℤ) hconn hV hE e₀ hA hB hτ
      hx hbd)
    oA hoA oB hoB W ψ hψbd hψker l
    (fun i => by
      rw [hψ (l i) (Pi.single i 1) (congrArg Additive.ofMul (hl i)).symm, one_smul]
      exact congrArg _ (funext fun i' => by
        rcases eq_or_ne i' i with rfl | h <;> simp [castVec, *]))
    _ ψA hψA a
    (fun j => by
      rw [hψAf (a j) (Pi.single j 1) (congrArg Additive.ofMul (ha j)).symm, one_smul]
      exact congrArg _ (funext fun i' => by
        rcases eq_or_ne i' j with rfl | h <;> simp [castVec, *]))
    (blocks id fun _ => -P) (blocks σ Y)
    (coordinates_edgeDiff_gens φ α D hφτ oB hoB W q ψ hψ a P (fun j => hPc j)
      (fun ω j => (hloop ω j).trans (hloop 1 j).symm) Y (fun ω j => hYc ω j))
  -- the relations are independent
  have hWb : Function.Injective (blocks id fun _ : G ⧸ R => W).mulVec := by
    intro w w' h
    funext x
    have h1 : W.mulVec (fun j => w (x.1, j)) = W.mulVec fun j => w' (x.1, j) := funext fun i => by
      have := congrFun h (x.1, i)
      simpa [blocks, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, ite_mul] using this
    exact congrFun (hW h1) x.2
  have hmain := bijective_mulVec_of_isMonic_pencil _ _ _ hWb p hp hkerp hΔ (by
    rw [hb, Fintype.card_prod, Fintype.card_fin, ← Nat.card_eq_fintype_card (α := G ⧸ R),
      Subgroup.index_eq_card])
  have hσ : Function.Injective σ := mul_right_injective _
  have hlin : ∀ (M : Matrix (Fin m) (Fin c) ℤ) (x : Fin c → L),
      (∀ j, q (fun i => M i j) = Additive.ofMul (Abelianization.of (x j))) →
      ∀ v, q (M.mulVec v) = ∑ j, v j • Additive.ofMul (Abelianization.of (x j)) := by
    intro M x hMx v
    rw [Matrix.mulVec_eq_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [op_smul_eq_smul, map_zsmul, ← hMx j]
    rfl
  constructor
  · intro hm
    have h := bijective_of_bijective_mulVec_blocks W q hq hqker id Function.injective_id
      (fun _ => -P) (hmain.1 hm) (1 : G ⧸ R)
    refine conditions_of_bijective_sum _ _ (K := LA) rfl e a hea
      (fun j => ⟨Subgroup.inclusion D.le (a j : A), hmemA j⟩) (fun j => rfl) ?_ ?_
    · refine (Subgroup.eq_top_iff' _).2 fun b => ?_
      obtain ⟨a', ha', hab⟩ := Subgroup.mem_map.1 (hR.ge (Subgroup.mem_map_of_mem α b.2))
      have hb' : (Subgroup.inclusion D.le ⟨a', ha'⟩)⁻¹ * b ∈ L := by
        show α _ = 1
        simp [hab]
      simpa using Subgroup.mul_mem _
        (Subgroup.mem_sup_left ((Subgroup.inclusion D.le).mem_range.2 ⟨⟨a', ha'⟩, rfl⟩))
        (Subgroup.mem_sup_right hb')
    · convert (neg_involutive.bijective (α := Additive (Abelianization L))).comp h using 1
      funext v
      rw [Function.comp_apply, Matrix.neg_mulVec, map_neg, neg_neg,
        hlin P (fun j => ⟨Subgroup.inclusion D.le (a j : A), hmemA j⟩) fun j =>
          (hPc j).trans (by rw [hloop 1 j])]
  · intro hm
    have h := bijective_of_bijective_mulVec_blocks W q hq hqker σ hσ Y (hmain.2 hm) (1 : G ⧸ R)
    have hmemc : ∀ j, D.conjHom (a j : A) ∈ L := fun j => by
      show α (D.τ⁻¹ * _ * D.τ) = 1
      simp [hmemA j]
    refine conditions_of_bijective_sum _ _ (K := LA) ?_ e a hea
      (fun j => ⟨D.conjHom (a j : A), hmemc j⟩) (fun j => rfl) ?_ ?_
    · ext x
      show α (D.τ⁻¹ * (x : π) * D.τ) = 1 ↔ α (x : π) = 1
      rw [map_mul, map_mul, map_inv, mul_eq_one_iff_eq_inv, mul_eq_left]
    · refine (Subgroup.eq_top_iff' _).2 fun b => ?_
      obtain ⟨a', ha', hab⟩ := Subgroup.mem_map.1
        (hR.ge (hN.conj_mem _ (Subgroup.mem_map_of_mem α b.2) (α D.τ)))
      have hb' : (D.conjHom ⟨a', ha'⟩)⁻¹ * b ∈ L := by
        show α _ = 1
        simp [EdgeData.conjHom, hab, mul_assoc]
      simpa using Subgroup.mul_mem _
        (Subgroup.mem_sup_left (D.conjHom.mem_range.2 ⟨⟨a', ha'⟩, rfl⟩))
        (Subgroup.mem_sup_right hb')
    · -- undo the conjugation inside the vertex group
      let g : B := oB.carry (α D.τ⁻¹ * Quotient.out (1 : G ⧸ R))
      let θ : L ≃* L := MulAut.conjNormal g⁻¹
      let Θ : Additive (Abelianization L) ≃+ Additive (Abelianization L) :=
        MulEquiv.toAdditive θ.abelianizationCongr
      convert Θ.symm.bijective.comp h using 1
      funext v
      rw [Function.comp_apply, hlin (Y 1) _ (fun j => hYc 1 j), map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_zsmul, eq_comm]
      refine congrArg _ (Θ.symm_apply_eq.2 ?_)
      have hfix : (D.conjHom (a j : A))⁻¹ • (α D.τ⁻¹ * Quotient.out (1 : G ⧸ R)) =
          α D.τ⁻¹ * Quotient.out (1 : G ⧸ R) := by
        show α ((D.conjHom (a j : A))⁻¹ : B) * _ = _
        rw [show α ((D.conjHom (a j : A))⁻¹ : B) = 1 from inv_mem (hmemc j), one_mul]
      refine congrArg (fun y => Additive.ofMul (Abelianization.of y)) (Subtype.ext ?_)
      simp only [OrbitSection.loop, hfix]
      simp [θ, g]

end TwistedAlexanderB.Detection
