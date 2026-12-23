import Canon.NumberTheory.PAdicHodge.PotentiallySemistable
import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.Topology.LocallyConstant.Basic

open CategoryTheory PAdicHodge

noncomputable section

namespace NT.Witnesses.NumberTheory.PAdicHodge.PotentiallySemistable

/-- A finite set with a continuous action of `G` (every stabilizer open): the Galois set of
`K̄`-points of a zero-dimensional variety over `K`. -/
structure ArtinSet (G : Type) [Group G] [TopologicalSpace G] where
  /-- The underlying finite set. -/
  carrier : Type
  [fintype : Fintype carrier]
  [mulAction : MulAction G carrier]
  isOpen_stabilizer : ∀ x : carrier, IsOpen (MulAction.stabilizer G x : Set G)

attribute [instance] ArtinSet.fintype ArtinSet.mulAction

variable {G : Type} [Group G] [TopologicalSpace G]

instance : CoeSort (ArtinSet G) Type := ⟨ArtinSet.carrier⟩

/-- Finite continuous `G`-sets with `G`-equivariant maps. -/
instance : Category (ArtinSet G) where
  Hom X Y := X →[G] Y
  id X := MulActionHom.id G
  comp f g := g.comp f

/-- A morphism of Artin sets as a `G`-equivariant map. -/
def ArtinSet.toHom {X Y : ArtinSet G} (φ : X ⟶ Y) : X →[G] Y := φ

/-- The function space `X → ℚ_p` with `(g • f)(x) = f(g⁻¹ • x)`. -/
def funRep (p : ℕ) [Fact p.Prime] (X : Type) [MulAction G X] :
    Representation ℚ_[p] G (X → ℚ_[p]) where
  toFun g := LinearMap.funLeft ℚ_[p] ℚ_[p] (fun x ↦ g⁻¹ • x)
  map_one' := by ext; simp
  map_mul' g h := by ext f x; simp [mul_smul]

omit [TopologicalSpace G] in
theorem funRep_apply (p : ℕ) [Fact p.Prime] (X : Type) [MulAction G X] (g : G)
    (f : X → ℚ_[p]) (x : X) : funRep p X g f x = f (g⁻¹ • x) := rfl

/-- The realization `X ↦ (X → ℚ_p)`, contravariant in `X`. -/
def realizationFunctor (p : ℕ) [Fact p.Prime] : (ArtinSet G)ᵒᵖ ⥤ FDRep ℚ_[p] G where
  obj X := FDRep.of (funRep p X.unop)
  map {X Y} φ :=
    { hom := FGModuleCat.ofHom (LinearMap.funLeft ℚ_[p] ℚ_[p] (ArtinSet.toHom φ.unop))
      comm := fun g ↦ by
        ext f y
        change f (g⁻¹ • ArtinSet.toHom φ.unop y) = f (ArtinSet.toHom φ.unop (g⁻¹ • y))
        rw [MulActionHom.map_smul] }
  map_id X := by
    ext f x
    rfl
  map_comp f g := by
    ext v x
    rfl

theorem funRep_eventually_eq (p : ℕ) [Fact p.Prime] [IsTopologicalGroup G] (X : ArtinSet G)
    (f : X → ℚ_[p]) (g₀ : G) : ∀ᶠ g in nhds g₀, funRep p X g f = funRep p X g₀ f := by
  let S : Set G := ⋂ x : X, (MulAction.stabilizer G x : Set G)
  have hS : S ∈ nhds (g₀⁻¹ * g₀) := by
    rw [inv_mul_cancel]
    refine IsOpen.mem_nhds (isOpen_iInter_of_finite fun x ↦ X.isOpen_stabilizer x) ?_
    simp [S]
  have hc : Continuous fun g : G ↦ g₀⁻¹ * g := continuous_const.mul continuous_id
  filter_upwards [hc.continuousAt.preimage_mem_nhds hS] with g hg
  have hmem : ∀ x : X, (g₀⁻¹ * g) • x = x := fun x ↦ by
    simpa [S] using Set.mem_iInter.mp hg x
  funext x
  rw [funRep_apply, funRep_apply]
  congr 1
  have h := hmem (g⁻¹ • x)
  rw [mul_smul, smul_inv_smul] at h
  exact h.symm

theorem isContinuousRep_realization (p : ℕ) [Fact p.Prime] [IsTopologicalGroup G]
    (X : (ArtinSet G)ᵒᵖ) : IsContinuousRep p ((realizationFunctor p).obj X) := by
  intro f
  let _ : TopologicalSpace ((realizationFunctor (G := G) p).obj X) := moduleTopology ℚ_[p] _
  apply IsLocallyConstant.continuous
  rw [IsLocallyConstant.iff_eventually_eq]
  exact funRep_eventually_eq p X.unop f

/-- The `p`-adic realization of Artin motives over `K`, `h⁰(X) ↦ H⁰_ét(X_{K̄}, ℚ_p)`. -/
def artinRealization (p : ℕ) [Fact p.Prime] [IsTopologicalGroup G] :
    PAdicRealization p G (ArtinSet G)ᵒᵖ where
  functor := realizationFunctor p
  isContinuous := isContinuousRep_realization p

/-- `dim H_p(h⁰ X) = #X`: the realization is not the zero functor. -/
theorem finrank_artinRealization (p : ℕ) [Fact p.Prime] [IsTopologicalGroup G]
    (X : ArtinSet G) :
    Module.finrank ℚ_[p] ((artinRealization (G := G) p).functor.obj (Opposite.op X)) =
      Fintype.card X :=
  Module.finrank_fintype_fun_eq_card ℚ_[p]

instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- The `3`-adic realization of Artin motives over `ℚ_3`: finite continuous `G_{ℚ_3}`-sets `X`
(Krull topology) go to `X → ℚ_3` with the permutation action.
See more: Fontaine, *Représentations p-adiques semi-stables*, §6.3.1 (p. 178). -/
def artinRealizationQ3 :
    PAdicRealization 3 (Field.absoluteGaloisGroup ℚ_[3])
      (ArtinSet (Field.absoluteGaloisGroup ℚ_[3]))ᵒᵖ :=
  artinRealization 3

/-- The trivial Artin set `Fin n` (`h⁰` of `Spec (ℚ_3 × ⋯ × ℚ_3)`). -/
def trivialArtinSet (n : ℕ) : ArtinSet (Field.absoluteGaloisGroup ℚ_[3]) where
  carrier := Fin n
  mulAction := { smul := fun _ x ↦ x, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
  isOpen_stabilizer x := by
    convert isOpen_univ
    ext g
    exact iff_of_true rfl trivial

/-- `H_3(h⁰ Spec ℚ_3²)` is two-dimensional. -/
theorem finrank_artinRealizationQ3_two :
    Module.finrank ℚ_[3]
      (artinRealizationQ3.functor.obj (Opposite.op (trivialArtinSet 2))) = 2 := by
  rw [artinRealizationQ3, finrank_artinRealization]
  exact Fintype.card_fin 2

end NT.Witnesses.NumberTheory.PAdicHodge.PotentiallySemistable

