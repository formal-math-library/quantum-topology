import Canon.NumberTheory.PAdicHodge.PotentiallySemistable
import Mathlib.FieldTheory.SplittingField.Construction

open Polynomial TensorProduct CategoryTheory
noncomputable section

namespace PAdicHodge

variable (p : ℕ) [Fact p.Prime]

section Relative

variable {G : Type} [Group G] {K₀ B V : Type*} [Field K₀] [CommRing B] [Algebra K₀ B]
  [Algebra ℚ_[p] B] [Algebra ℚ_[p] K₀] [IsScalarTower ℚ_[p] K₀ B] [AddCommGroup V] [Module ℚ_[p] V]

/-- `V` is potentially `B`-admissible: a `p`-adic representation which is `B`-admissible as a
representation of `G_{K'}` for some finite `K'/K`, i.e. for some open subgroup `H`,
`B ⊗_{B^H} (B ⊗_{ℚ_p} V)^H → B ⊗_{ℚ_p} V` is bijective.
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, Definition 6.56.
See more: Fontaine, *Représentations p-adiques semi-stables*, §1.8.5, unnumbered.
Catalogue: nt-def-potentially-b-admissible-representation. -/
def IsPotentiallyAdmissible [TopologicalSpace G] (act : G → B →ₐ[K₀] B) (W : FDRep ℚ_[p] G) :
    Prop :=
  IsContinuousRep p W ∧ ∃ H : OpenSubgroup G,
    Function.Bijective ((relInvariants p act (H : Subgroup G) W.ρ).subtype.liftBaseChange B)

/-- For `I ⊴ G` and an action `act` of `G` on `B`, the action of `G ⧸ I` on `(B ⊗_{ℚ_p} V)^I`
induced by `g(b ⊗ v) = g b ⊗ g v` (`K₀`-linear, `B^I`-semilinear).
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, §7.2.3, p. 154, prose.
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, proof of Prop. 7.16, p. 154.
Catalogue: nt-con-the-relative-de-rham-functor-d-dr-p-v-for-the-inertia-subgro.
Catalogue: nt-con-the-relative-semi-stable-functor-d-st-p-v-for-the-inertia-su. -/
def relInvariantsRep (act : G → B →ₐ[K₀] B) (hone : act 1 = AlgHom.id K₀ B)
    (hmul : ∀ g h, act (g * h) = (act g).comp (act h)) (I : Subgroup G) [I.Normal]
    (ρ : Representation ℚ_[p] G V) : G ⧸ I →* Module.End K₀ (relInvariants p act I ρ) :=
  have hT : ∀ a b : G, AlgebraTensorModule.map (act (a * b)).toLinearMap (ρ (a * b)) =
      AlgebraTensorModule.map (act a).toLinearMap (ρ a) ∘ₗ
        AlgebraTensorModule.map (act b).toLinearMap (ρ b) := fun a b ↦ by
    rw [hmul, map_mul, Module.End.mul_eq_comp, AlgHom.comp_toLinearMap,
      AlgebraTensorModule.map_comp]
  QuotientGroup.lift I
    { toFun := fun g ↦
        { toFun := fun x ↦ ⟨AlgebraTensorModule.map (act g).toLinearMap (ρ g) x, fun h hh ↦ by
            rw [← LinearMap.comp_apply, ← hT, show h * g = g * (g⁻¹ * h * g) by group, hT,
              LinearMap.comp_apply, x.2 _ (Subgroup.Normal.conj_mem' inferInstance h hh g)]⟩
          map_add' := fun x y ↦ Subtype.ext (map_add _ x.1 y.1)
          map_smul' := fun c x ↦ Subtype.ext (map_smul _ c x.1) }
      map_one' := LinearMap.ext fun x ↦ Subtype.ext <| by
        change AlgebraTensorModule.map (act 1).toLinearMap (ρ 1) x.1 = x.1
        rw [hone, map_one, AlgHom.toLinearMap_id, Module.End.one_eq_id,
          AlgebraTensorModule.map_id, LinearMap.id_apply]
      map_mul' := fun a b ↦ LinearMap.ext fun x ↦ Subtype.ext (LinearMap.congr_fun (hT a b) x.1) }
    fun h hh ↦ (MonoidHom.mem_ker).2 (LinearMap.ext fun x ↦ Subtype.ext (x.2 h hh))

/-- The `ℚ_p`-representation of `G` on `ℚ_p` given by a character `η : G → ℚ_p^×`.
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, §7.2.6, unnumbered.
Catalogue: nt-def-character-attached-to-a-1-dimensional-p-adic-representation. -/
def characterRep (η : G →* ℚ_[p]ˣ) : Representation ℚ_[p] G ℚ_[p] :=
  (algebraMap ℚ_[p] (Module.End ℚ_[p] ℚ_[p])).toMonoidHom.comp ((Units.coeHom ℚ_[p]).comp η)

/-- A character `η : G → ℚ_p^×` is `B`-admissible: the representation `ℚ_p(η)` is, i.e.
`B ⊗_{B^G} (B ⊗_{ℚ_p} ℚ_p(η))^G → B ⊗_{ℚ_p} ℚ_p(η)` is bijective. The comparison is over
`B^G = fixedSubalgebra act ⊤`, not over the field parameter `K₀` of the action (it is upstream
`IsAdmissible` when `B^G = K₀`).
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, §7.2.6, unnumbered.
Catalogue: nt-def-character-attached-to-a-1-dimensional-p-adic-representation. -/
def IsAdmissibleCharacter (act : G → B →ₐ[K₀] B) (η : G →* ℚ_[p]ˣ) : Prop :=
  Function.Bijective ((relInvariants p act ⊤ (characterRep p η)).subtype.liftBaseChange B)

end Relative

/-- `V` (an `ℓ`-adic representation, `ℓ ≠ p` in the source) is potentially semi-stable: continuous,
and some open subgroup of the inertia subgroup `I` acts unipotently (`ρ(g) − 1` nilpotent).
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, p. 143, unnumbered.
Catalogue: nt-def-potentially-semi-stable-adic-representation-2. -/
def IsPotentiallyUnipotent {G : Type} [Group G] [TopologicalSpace G] (ℓ : ℕ) [Fact ℓ.Prime]
    (I : Subgroup G) (W : FDRep ℚ_[ℓ] G) : Prop :=
  IsContinuousRep ℓ W ∧ ∃ U : OpenSubgroup I, ∀ g ∈ U, IsNilpotent (W.ρ (g : G) - 1)

section Character

variable {G : Type} [Group G]

/-- The character `η : G → ℚ_p^×` of `V`, `η = det ∘ ρ`: for `dim V = 1`, `g v = η(g) v`.
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, §7.2.6, unnumbered.
Catalogue: nt-def-character-attached-to-a-1-dimensional-p-adic-representation. -/
def repCharacter (W : FDRep ℚ_[p] G) : G →* ℚ_[p]ˣ :=
  (LinearMap.det.comp W.ρ).toHomUnits

variable (Kbar : Type*) [Field Kbar] [Algebra ℚ_[p] Kbar]

/-- `ℚ_{p^r} ⊆ K̄`, the unramified extension of `ℚ_p` of degree `r` (for `K̄` algebraically
closed): the subfield of `K̄` generated over `ℚ_p` by the roots of `X^{p^r} − X`.
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, §7.2.8, p. 158, prose.
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, Definition 7.35.
Catalogue: nt-def-reduced-dimension-of-a-p-adic-representation. -/
abbrev UnramifiedExt (r : ℕ) : Type _ :=
  IntermediateField.adjoin ℚ_[p] ((X ^ p ^ r - X : ℚ_[p][X]).rootSet Kbar)

/-- `V` can be endowed with a structure of `ℚ_{p^r}`-representation: a `ℚ_p`-algebra map
`f : ℚ_{p^r} → End_{ℚ_p}(V)` for which `G` acts semilinearly, `g(λ v) = g(λ) g(v)`, with `G`
acting on `ℚ_{p^r} ⊆ K̄` through its action on `K̄` (which stabilises `ℚ_{p^r}`); i.e.
`ρ(g) f(a) = f(b) ρ(g)` whenever `b = g • a` in `K̄`.
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, Definition 7.35.
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, Definition 7.23.
Catalogue: nt-def-reduced-dimension-of-a-p-adic-representation. -/
def HasUnramifiedStructure [MulSemiringAction G Kbar] [SMulCommClass G ℚ_[p] Kbar]
    [IsAlgClosed Kbar] (r : ℕ) (W : FDRep ℚ_[p] G) : Prop :=
  ∃ f : UnramifiedExt p Kbar r →ₐ[ℚ_[p]] Module.End ℚ_[p] W,
    ∀ (g : G) (a b : UnramifiedExt p Kbar r), (b : Kbar) = g • (a : Kbar) →
      W.ρ g * f a = f b * W.ρ g

/-- The reduced dimension `dim_{ℚ_p} V / r`, `r ≥ 1` the largest integer with a (semilinear)
`ℚ_{p^r}`-structure on `V` (`0` for `V = 0`).
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, Definition 7.35.
Catalogue: nt-def-reduced-dimension-of-a-p-adic-representation. -/
def reducedDim [MulSemiringAction G Kbar] [SMulCommClass G ℚ_[p] Kbar] [IsAlgClosed Kbar]
    (W : FDRep ℚ_[p] G) : ℕ :=
  Module.finrank ℚ_[p] W / sSup {r | 1 ≤ r ∧ HasUnramifiedStructure p Kbar r W}

end Character

variable {Kbar : Type*} [NormedField Kbar] [NormedAlgebra ℚ_[p] Kbar] {Bcris : Type*}
  [CommRing Bcris] [Algebra ℚ_[p] Bcris] {K₀ K : Type*} [Field K₀] [Field K] [Algebra K₀ Bcris]
  [Algebra K₀ K] {G : Type} [Group G] [MulSemiringAction G Kbar] {BdR : Type*} [Field BdR]
  [Algebra Bcris BdR] [Algebra Kbar BdR] [Algebra K BdR] [Algebra K₀ BdR] [IsScalarTower K₀ K BdR]
  [IsScalarTower K₀ Bcris BdR] [Algebra ℚ_[p] K₀] [IsScalarTower ℚ_[p] K₀ Bcris] {V : Type*}
  [AddCommGroup V] [Module ℚ_[p] V] [Algebra ℚ_[p] BdR] [IsScalarTower ℚ_[p] K₀ BdR]
  (P : PeriodData p K₀ K Kbar G Bcris BdR) (I : Subgroup G)

/-- `D_{dR,P}(V) = (B_dR ⊗_{ℚ_p} V)^{I_K}`, a module over `P = B_dR^{I_K}`.
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, §7.2.3, p. 154, prose.
Catalogue: nt-con-the-relative-de-rham-functor-d-dr-p-v-for-the-inertia-subgro. -/
def ddrInertia (ρ : Representation ℚ_[p] G V) :=
  relInvariants p (P.actDRAlgHom p) I ρ

/-- The action of `G_k = G_K ⧸ I_K` on `D_{dR,P}(V)`, through `g ⊗ g`.
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, §7.2.3, p. 154, prose.
Catalogue: nt-con-the-relative-de-rham-functor-d-dr-p-v-for-the-inertia-subgro. -/
def ddrInertiaRep [I.Normal] (ρ : Representation ℚ_[p] G V) :
    G ⧸ I →* Module.End K₀ (relInvariants p (P.actDRAlgHom p) I ρ) :=
  relInvariantsRep p (P.actDRAlgHom p) (AlgHom.ext fun b ↦ RingHom.congr_fun P.actDR_one b)
    (fun g h ↦ AlgHom.ext fun b ↦ RingHom.congr_fun (P.actDR_mul g h) b) I ρ

/-- `D_{st,P}(V) = (B_st ⊗_{ℚ_p} V)^{I_K}`, a module over `P₀ = B_st^{I_K}`.
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, proof of Prop. 7.16, p. 154.
Catalogue: nt-con-the-relative-semi-stable-functor-d-st-p-v-for-the-inertia-su. -/
def dstInertia (ρ : Representation ℚ_[p] G V) :=
  relInvariants p (P.bstAction p) I ρ

/-- The action of `G_k = G_K ⧸ I_K` on `D_{st,P}(V)`, through `g ⊗ g`.
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, proof of Prop. 7.16, p. 154.
Catalogue: nt-con-the-relative-semi-stable-functor-d-st-p-v-for-the-inertia-su. -/
def dstInertiaRep [I.Normal] (ρ : Representation ℚ_[p] G V) :
    G ⧸ I →* Module.End K₀ (relInvariants p (P.bstAction p) I ρ) :=
  relInvariantsRep p (P.bstAction p)
    (by
      have hc : P.cocycle 1 = 0 := by
        have := P.cocycle_mul 1 1
        rw [one_mul, P.act_one, AlgHom.id_apply] at this
        exact left_eq_add.1 this
      refine Polynomial.algHom_ext' (AlgHom.ext fun b ↦ ?_) ?_
      · simp only [PeriodData.bstAction, P.act_one, AlgHom.coe_comp,
          AlgHom.coe_restrictScalars', coe_mapAlgHom, Function.comp_apply, CAlgHom_apply,
          map_C, RingHom.coe_coe, AlgHom.coe_id, id_eq, aeval_C, algebraMap_eq]
      · simp only [PeriodData.bstAction, hc, map_zero, add_zero, AlgHom.coe_comp,
          AlgHom.coe_restrictScalars', coe_mapAlgHom, Function.comp_apply, map_X, aeval_X,
          AlgHom.coe_id, id_eq])
    (fun g h ↦ by
      refine Polynomial.algHom_ext' (AlgHom.ext fun b ↦ ?_) ?_
      · simp only [PeriodData.bstAction, P.act_mul, AlgHom.coe_comp, AlgHom.coe_restrictScalars',
          coe_mapAlgHom, Function.comp_apply, CAlgHom_apply, map_C, RingHom.coe_coe, aeval_C,
          algebraMap_eq]
      · simp only [PeriodData.bstAction, P.cocycle_mul, map_add, AlgHom.coe_comp,
          AlgHom.coe_restrictScalars', coe_mapAlgHom, Function.comp_apply, map_X, aeval_X,
          Polynomial.map_add, map_C, RingHom.coe_coe, aeval_C, algebraMap_eq, add_assoc]) I ρ

end PAdicHodge
