import Canon.AlgebraicGeometry.FarguesFontaine.BeilinsonDrinfeld.Hecke
import Mathlib.AlgebraicGeometry.StructureSheaf
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Limits PeriodSheaf
  CategoryTheory.PresheafOfGroups

noncomputable section

namespace NT.Witnesses.AlgebraicGeometry.FarguesFontaine.BeilinsonDrinfeld.Hecke

/-- `𝔾_m` on commutative rings: `R ↦ Rˣ`. -/
abbrev unitsFunctor : CommRingCat.{u} ⥤ GrpCat.{u} :=
  forget₂ CommRingCat CommMonCat ⋙ forget₂ CommMonCat MonCat ⋙ MonCat.units

/-- The ring `B⁺ = ℤ₂`, the completion of `ℤ` along the divisor `(2)`. -/
abbrev Bplus : Type := BDivPlus (Ideal.span {(2 : ℤ)})

/-- The Zariski site of `Spec B⁺`. -/
abbrev SpecSite : Type := Opens (PrimeSpectrum.Top Bplus)

/-- The Zariski topology on the opens of `Spec B⁺`. -/
abbrev zariski : GrothendieckTopology SpecSite :=
  Opens.grothendieckTopology (PrimeSpectrum.Top Bplus)

/-- The sheaf of groups `𝒢 = 𝔾_m(𝒪) = 𝒪^×` on `Spec B⁺`. -/
abbrev unitsSheaf : SpecSiteᵒᵖ ⥤ GrpCat.{0} :=
  (Spec.structureSheaf Bplus).obj ⋙ unitsFunctor

/-- `𝒪^×` is a sheaf of sets on `Spec B⁺`: `𝒪` is a sheaf and `R ↦ Rˣ` preserves limits. -/
theorem unitsSheaf_isSheaf : Presheaf.IsSheaf zariski (unitsSheaf ⋙ forget GrpCat) :=
  Presheaf.isSheaf_comp_of_isSheaf zariski (Spec.structureSheaf Bplus).obj
    (unitsFunctor ⋙ forget GrpCat) (Spec.structureSheaf Bplus).property

/-- `𝒪^×(V)` acting on itself by multiplication. -/
instance unitsAction (V : SpecSiteᵒᵖ) :
    MulAction (unitsSheaf.obj V) ((unitsSheaf ⋙ forget GrpCat).obj V) :=
  Monoid.toMulAction (unitsSheaf.obj V)

/-- The trivial `𝔾_m`-bundle on `Spec B⁺`: the `𝒪^×`-torsor `𝒪^×`. -/
def trivialTorsor : SheafTorsor zariski unitsSheaf where
  obj := unitsSheaf ⋙ forget GrpCat
  isSheaf := unitsSheaf_isSheaf
  mulAction := unitsAction
  map_smul f g q := map_mul (unitsSheaf.map f).hom g q
  isPretransitive V := ⟨fun (x y : unitsSheaf.obj V) => ⟨y * x⁻¹, inv_mul_cancel_right y x⟩⟩
  eq_one_of_smul_eq g q h := mul_eq_right.1 h
  locallyNonempty X := by
    rw [(Sieve.id_mem_iff_eq_top (S := Sieve.generate fun Y _ =>
      Nonempty ((unitsSheaf ⋙ forget GrpCat).obj (op Y)))).1
      ⟨X, 𝟙 X, 𝟙 X, ⟨(1 : unitsSheaf.obj (op X))⟩, Category.id_comp _⟩]
    exact zariski.top_mem X

/-- The divisor `ξ = 2` as an element of `B⁺ = ℤ₂`. -/
abbrev ξ : Bplus := algebraMap ℤ Bplus 2

/-- `U = Spec B = D(2) ⊆ Spec B⁺`, the complement of the divisor. -/
abbrev U : SpecSite := PrimeSpectrum.basicOpen ξ

/-- The `B⁺`-algebra structure on the sections of `𝒪` over `V`. -/
instance sectionsAlgebra (V : SpecSiteᵒᵖ) :
    Algebra Bplus ((Spec.structureSheaf Bplus).obj.obj V) :=
  StructureSheaf.openAlgebra Bplus V

/-- `𝒪(D(2)) = B⁺[1/2]`. -/
instance sections_isLocalization :
    IsLocalization.Away ξ ((Spec.structureSheaf Bplus).obj.obj (op U)) :=
  StructureSheaf.IsLocalization.to_basicOpen Bplus ξ

/-- `ξ = 2` as a section of `𝒪^×` over `D(2)`: `2` is invertible in `𝒪(D(2)) = B⁺[1/2]`. -/
def ξUnit : unitsSheaf.obj (op U) :=
  (IsLocalization.Away.algebraMap_isUnit
    (S := (Spec.structureSheaf Bplus).obj.obj (op U)) ξ).unit

/-- `ξ = 2` is not the restriction to `D(2)` of a unit of `B⁺ = ℤ₂ = 𝒪(Spec B⁺)`: the point
`gmTrivializedTorsor` of `Gr_{𝔾_m}` is not the base point. -/
theorem ξUnit_ne_res (g : unitsSheaf.obj (op ⊤)) :
    (unitsSheaf.map (homOfLE le_top : U ⟶ ⊤).op).hom g ≠ ξUnit := by
  intro h
  let S := (Spec.structureSheaf Bplus).obj.obj (op U)
  let e := StructureSheaf.globalSectionsIso Bplus
  let g' : ((Spec.structureSheaf Bplus).obj.obj (op ⊤))ˣ := g
  let v : Bplus := e.inv.hom (g' : _)
  have hv : e.hom.hom v = g' := by
    change (e.inv ≫ e.hom).hom (g' : _) = _
    rw [e.inv_hom_id]
    rfl
  have hvu : IsUnit v := g'.isUnit.map e.inv.hom
  have h1 := congrArg (fun w : unitsSheaf.obj (op U) => ((show S ˣ from w) : S)) h
  change ((Spec.structureSheaf Bplus).obj.map (homOfLE le_top : U ⟶ ⊤).op).hom (g' : _) =
    algebraMap Bplus S ξ at h1
  rw [← hv] at h1
  change algebraMap Bplus S v = algebraMap Bplus S ξ at h1
  obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalization.eq_iff_exists
    (M := Submonoid.powers ξ) (S := S)).1 h1
  change ξ ^ k * v = ξ ^ k * ξ at hk
  have h2 := congrArg (AdicCompletion.evalₐ (Ideal.span {(2 : ℤ)}) (k + 1)) hk
  rw [map_mul, map_mul, map_pow, AlgHom.commutes, ← pow_succ] at h2
  have hz : (algebraMap ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)} ^ (k + 1)) 2) ^ (k + 1) = 0 := by
    rw [← map_pow, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.span_singleton_pow]
    exact Ideal.mem_span_singleton_self _
  rw [hz] at h2
  have h3 := ((hvu.map (AdicCompletion.evalₐ (Ideal.span {(2 : ℤ)}) (k + 1))).mul_left_eq_zero).1 h2
  rw [← map_pow, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h3
  have h4 := Int.le_of_dvd (by positivity) h3
  rw [pow_succ] at h4
  linarith [pow_pos (two_pos : (0 : ℤ) < 2) k]

/-- The restriction of `ξUnit` to `V → U`. -/
def ξOn (V : Over U) : unitsSheaf.obj (op V.left) := (unitsSheaf.map V.hom.op).hom ξUnit

theorem ξOn_map {V W : Over U} (f : W ⟶ V) :
    (unitsSheaf.map f.left.op).hom (ξOn V) = ξOn W := by
  simp only [ξOn, ← GrpCat.comp_apply, ← Functor.map_comp, ← op_comp, Over.w]

/-- Inhabitant: the trivial `𝔾_m`-bundle on `Spec ℤ₂` with the trivialisation `2` over
`Spec ℚ₂ = D(2)`, the point `2⁻¹ℤ₂` of `Gr_{𝔾_m,Div¹}` (Fargues–Scholze, Definition VI.1.8). -/
def gmTrivializedTorsor : TrivializedTorsor zariski unitsSheaf U where
  torsor := trivialTorsor
  trivialization := ξUnit

/-- Multiplication by `2` on `𝒪^×` over `D(2)`. -/
def mulξ : (Over.forget U).op ⋙ trivialTorsor.obj ≅ (Over.forget U).op ⋙ trivialTorsor.obj :=
  NatIso.ofComponents (fun V => (Equiv.mulRight (ξOn V.unop)).toIso) fun {V W} f => by
    ext q
    change (unitsSheaf.map f.unop.left.op).hom
        ((show unitsSheaf.obj (op V.unop.left) from q) * ξOn V.unop) =
      (unitsSheaf.map f.unop.left.op).hom q * ξOn W.unop
    rw [map_mul, ξOn_map]

/-- Inhabitant: the modification `𝒪^× ≅ 𝒪^×` over `Spec ℚ₂ = D(2)` by multiplication by `2`,
the point of `Hck_{𝔾_m,Div¹}` of the cocharacter `µ = 1` (Fargues–Scholze, Definition VI.1.6). -/
def gmTorsorModification : TorsorModification zariski unitsSheaf U where
  source := trivialTorsor
  target := trivialTorsor
  iso := mulξ
  iso_smul V g q := mul_assoc g q (ξOn V)

/-- The restriction to `V` of a global unit `u ∈ 𝒪^×(Spec B⁺) = B⁺ˣ`. -/
def unitOn (u : unitsSheaf.obj (op ⊤)) (V : SpecSite) : unitsSheaf.obj (op V) :=
  (unitsSheaf.map (homOfLE le_top : V ⟶ ⊤).op).hom u

theorem unitOn_map (u : unitsSheaf.obj (op ⊤)) {V W : SpecSite} (f : W ⟶ V) :
    (unitsSheaf.map f.op).hom (unitOn u V) = unitOn u W := by
  simp only [unitOn, ← GrpCat.comp_apply, ← Functor.map_comp, ← op_comp]
  rfl

/-- The automorphism of the trivial `𝔾_m`-bundle given by a global unit `u ∈ 𝔾_m(B⁺) = B⁺ˣ`:
right multiplication by `u` on `𝒪^×`. -/
def gmTorsorMul (u : unitsSheaf.obj (op ⊤)) : SheafTorsor.Iso trivialTorsor trivialTorsor where
  iso := NatIso.ofComponents (fun V => (Equiv.mulRight (unitOn u V.unop)).toIso) fun {V W} f => by
    ext q
    change (unitsSheaf.map f).hom ((show unitsSheaf.obj V from q) * unitOn u V.unop) =
      (unitsSheaf.map f).hom q * unitOn u W.unop
    rw [map_mul, ← unitOn_map u f.unop]
    rfl
  hom_smul V g q := mul_assoc g q (unitOn u V.unop)

/-- The unit `-1 ∈ B⁺ˣ = ℤ₂ˣ`, as a global section of `𝒪^×`. -/
def negOne : unitsSheaf.obj (op ⊤) :=
  show ((Spec.structureSheaf Bplus).obj.obj (op ⊤))ˣ from -1

/-- Inhabitant: the automorphism of the trivial `𝔾_m`-bundle on `Spec ℤ₂` by the unit
`-1 ∈ 𝔾_m(ℤ₂)`, an isomorphism of `G`-bundles (Fargues–Scholze, Definition VI.1.8); it is not
the identity (`gmTorsorNegOne_ne_refl`). -/
def gmTorsorNegOne : SheafTorsor.Iso trivialTorsor trivialTorsor := gmTorsorMul negOne

/-- `gmTorsorNegOne` is not the identity: `-1 ≠ 1` in `ℤ₂` (already in `ℤ / 4`). -/
theorem gmTorsorNegOne_ne_refl : gmTorsorNegOne ≠ SheafTorsor.Iso.refl trivialTorsor := by
  intro h
  have h1 := congrArg (fun e : SheafTorsor.Iso trivialTorsor trivialTorsor =>
    (show unitsSheaf.obj (op ⊤) from e.iso.hom.app (op ⊤) (1 : unitsSheaf.obj (op ⊤)))) h
  change (1 : unitsSheaf.obj (op ⊤)) * unitOn negOne ⊤ = 1 at h1
  rw [one_mul] at h1
  have h2 : unitOn negOne ⊤ = negOne := by
    change (unitsSheaf.map (𝟙 (op (⊤ : SpecSite)))).hom negOne = negOne
    rw [unitsSheaf.map_id]
    rfl
  rw [h2] at h1
  let e := StructureSheaf.globalSectionsIso Bplus
  have h3 := congrArg (fun w : unitsSheaf.obj (op ⊤) =>
    e.inv.hom ((show ((Spec.structureSheaf Bplus).obj.obj (op ⊤))ˣ from w) : _)) h1
  change e.inv.hom (-1) = e.inv.hom 1 at h3
  rw [map_neg, map_one] at h3
  have h4 := congrArg (AdicCompletion.evalₐ (Ideal.span {(2 : ℤ)}) 2) h3
  rw [map_neg, map_one, neg_eq_iff_add_eq_zero, one_add_one_eq_two] at h4
  have h5 : Ideal.Quotient.mk (Ideal.span {(2 : ℤ)} ^ 2) 2 = 0 := by
    rw [map_ofNat]
    exact h4
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h5
  omega

end NT.Witnesses.AlgebraicGeometry.FarguesFontaine.BeilinsonDrinfeld.Hecke
