import Canon.Models.ContractToPoint
import Canon.Models.NervePushoutLegs
import Canon.Models.FinalPoint.HomSpaceFull

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Limits MonoidalClosed

noncomputable section

namespace ConeOverPoint

open SSet ContractToPoint NervePushout

/-- Two maps `Δ¹ ⊗ A ⟶ S` that agree at `0` and are constant at `Δ⁰` at `1` are equal.
See more: Lurie, Higher Topos Theory, Definition 1.2.12.1.
Catalogue: none; auxiliary to ht-def-parametrized-spectra. -/
theorem eq_of_ends {A : SSet.{u + 1}} {H H' : Δ[1] ⊗ A ⟶ Spc.{u}}
    (h0 : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 A) ≫ H =
      lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 A) ≫ H')
    (h1 : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 A) ≫ H = const pt.{u})
    (h1' : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 A) ≫ H' = const pt.{u}) : H = H' :=
  (eq_contract H rfl h1).trans (eq_contract H' h0.symm h1').symm

/-- The map `Δ¹ ⊗ A ⟶ S` constant at `Δ⁰` is the contraction of the constant map.
See more: Lurie, Higher Topos Theory, Definition 1.2.12.1.
Catalogue: none; auxiliary to ht-def-parametrized-spectra. -/
theorem const_eq_of_ends {A : SSet.{u + 1}} {H : Δ[1] ⊗ A ⟶ Spc.{u}}
    (h0 : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 A) ≫ H = const pt.{u})
    (h1 : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 A) ≫ H = const pt.{u}) :
    H = const pt.{u} :=
  eq_of_ends (h0.trans (comp_const _ _).symm) h1 (comp_const _ _)

variable {K : SSet.{u + 1}} {p : K ⟶ Spc.{u}}

/-- The legs of a family `χ : B ⟶ Cone(p)` of cones, transposed twice: a map
`Δ¹ ⊗ (K ⊗ B) ⟶ S`, the first factor the cone direction (`0` the apex, `1` the diagram).
See more: Lurie, Higher Topos Theory, Definition 1.2.13.4.
Catalogue: none; auxiliary to ht-def-parametrized-spectra. -/
def legsFlat {B : SSet.{u + 1}} (χ : B ⟶ coneSpace p) : Δ[1] ⊗ (K ⊗ B) ⟶ Spc.{u} :=
  (expSHom Δ[1] Spc.{u}).Φ ((expIhom K _).Φ (χ ≫ pullback.fst _ _))

/-- `legsFlat` is natural in the family.
See more: Lurie, Higher Topos Theory, Definition 1.2.13.4.
Catalogue: none; auxiliary to ht-def-parametrized-spectra. -/
theorem legsFlat_comp {B B' : SSet.{u + 1}} (g : B' ⟶ B) (χ : B ⟶ coneSpace p) :
    legsFlat (g ≫ χ) = Δ[1] ◁ (K ◁ g) ≫ legsFlat χ := by
  unfold legsFlat
  rw [Category.assoc, (expIhom K _).nat, (expSHom Δ[1] _).nat]

/-- Families of cones with the same transposed legs have the same legs.
See more: Lurie, Higher Topos Theory, Definition 1.2.13.4.
Catalogue: none; auxiliary to ht-def-parametrized-spectra. -/
theorem fst_eq_of_legsFlat_eq {B : SSet.{u + 1}} {χ χ' : B ⟶ coneSpace p}
    (h : legsFlat χ = legsFlat χ') : χ ≫ pullback.fst _ _ = χ' ≫ pullback.fst _ _ :=
  (expIhom K _).Φ.injective ((expSHom Δ[1] _).Φ.injective h)

/-- At the end `0` of the cone direction, the legs are the apex.
See more: Lurie, Higher Topos Theory, Definition 1.2.13.4.
Catalogue: none; auxiliary to ht-def-parametrized-spectra. -/
theorem legsFlat_zero {B : SSet.{u + 1}} (χ : B ⟶ coneSpace p) :
    ((const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ▷ (K ⊗ B)) ≫
      legsFlat χ = snd _ _ ≫ snd _ _ ≫ χ ≫ pullback.snd _ _ := by
  have hc := congrArg (· ≫ fst _ _) (pullback.condition (f := lift
    ((ihom K).map (Spc.{u}.evVertex 0)) ((ihom K).map (Spc.{u}.evVertex 1)))
    (g := lift (curry (snd K Spc.{u} ≫ Spc.{u}.toEHomStdSimplexZero))
      (const (diagramVertex (p ≫ Spc.{u}.toEHomStdSimplexZero)))))
  simp only [Category.assoc, lift_fst] at hc
  unfold legsFlat
  rw [← expSHom_evVertex, ← uncurry_comp_map]
  change (expSHom Δ[0] Spc.{u}).Φ ((expIhom K _).Φ
    (χ ≫ pullback.fst _ _ ≫ (ihom K).map (Spc.{u}.evVertex 0))) = _
  rw [hc, ← Category.assoc, (expIhom K _).nat]
  change (expSHom Δ[0] Spc.{u}).Φ (K ◁ (χ ≫ pullback.snd _ _) ≫
    uncurry (curry (snd K Spc.{u} ≫ Spc.{u}.toEHomStdSimplexZero))) = _
  rw [uncurry_curry, ← Category.assoc, (expSHom Δ[0] _).nat]
  simp only [expSHom_toEHom, whiskerLeft_snd]

/-- At the end `1` of the cone direction, the legs are the diagram `p`.
See more: Lurie, Higher Topos Theory, Definition 1.2.13.4.
Catalogue: none; auxiliary to ht-def-parametrized-spectra. -/
theorem legsFlat_one {B : SSet.{u + 1}} (χ : B ⟶ coneSpace p) :
    ((const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ▷ (K ⊗ B)) ≫
      legsFlat χ = snd _ _ ≫ fst _ _ ≫ p := by
  have hc := congrArg (· ≫ snd _ _) (pullback.condition (f := lift
    ((ihom K).map (Spc.{u}.evVertex 0)) ((ihom K).map (Spc.{u}.evVertex 1)))
    (g := lift (curry (snd K Spc.{u} ≫ Spc.{u}.toEHomStdSimplexZero))
      (const (diagramVertex (p ≫ Spc.{u}.toEHomStdSimplexZero)))))
  simp only [Category.assoc, lift_snd] at hc
  unfold legsFlat
  rw [← expSHom_evVertex, ← uncurry_comp_map]
  change (expSHom Δ[0] Spc.{u}).Φ ((expIhom K _).Φ
    (χ ≫ pullback.fst _ _ ≫ (ihom K).map (Spc.{u}.evVertex 1))) = _
  have hd : (const (diagramVertex (p ≫ Spc.{u}.toEHomStdSimplexZero)) :
      B ⟶ (ihom K).obj (SimplicialCategory.sHom Δ[0] Spc.{u})) = stdSimplex.isTerminalObj₀.from B ≫
        yonedaEquiv.symm (diagramVertex (p ≫ Spc.{u}.toEHomStdSimplexZero)) := by
    rw [yonedaEquiv_symm_zero, comp_const]
  rw [hc, comp_const, comp_const, hd, diagramVertex, Equiv.symm_apply_apply, (expIhom K _).nat]
  change (expSHom Δ[0] Spc.{u}).Φ (K ◁ stdSimplex.isTerminalObj₀.from B ≫
    uncurry (curry (fst K Δ[0] ≫ p ≫ Spc.{u}.toEHomStdSimplexZero))) = _
  rw [uncurry_curry, ← Category.assoc, ← Category.assoc, (expSHom Δ[0] _).nat]
  simp only [expSHom_toEHom, whiskerLeft_snd, whiskerLeft_fst_assoc, Category.assoc]

/-- The transposed apex side of the cone-space square, for a map `P : B ⟶ S`.
See more: Lurie, Higher Topos Theory, Definition 1.2.13.4.
Catalogue: none; auxiliary to ht-def-parametrized-spectra. -/
theorem flat_apex {B : SSet.{u + 1}} (P : B ⟶ Spc.{u}) :
    (expSHom Δ[0] Spc.{u}).Φ ((expIhom K _).Φ
      (P ≫ curry (snd K Spc.{u} ≫ Spc.{u}.toEHomStdSimplexZero))) = snd _ _ ≫ snd _ _ ≫ P := by
  rw [(expIhom K _).nat]
  change (expSHom Δ[0] Spc.{u}).Φ (K ◁ P ≫
    uncurry (curry (snd K Spc.{u} ≫ Spc.{u}.toEHomStdSimplexZero))) = _
  rw [uncurry_curry, ← Category.assoc, (expSHom Δ[0] _).nat]
  simp only [expSHom_toEHom, whiskerLeft_snd]

/-- The transposed diagram side of the cone-space square.
See more: Lurie, Higher Topos Theory, Definition 1.2.13.4.
Catalogue: none; auxiliary to ht-def-parametrized-spectra. -/
theorem flat_diagram (B : SSet.{u + 1}) :
    (expSHom Δ[0] Spc.{u}).Φ ((expIhom K _).Φ
      (const (diagramVertex (p ≫ Spc.{u}.toEHomStdSimplexZero)) :
        B ⟶ (ihom K).obj (SimplicialCategory.sHom Δ[0] Spc.{u}))) = snd _ _ ≫ fst _ _ ≫ p := by
  have hd : (const (diagramVertex (p ≫ Spc.{u}.toEHomStdSimplexZero)) :
      B ⟶ (ihom K).obj (SimplicialCategory.sHom Δ[0] Spc.{u})) = stdSimplex.isTerminalObj₀.from B ≫
        yonedaEquiv.symm (diagramVertex (p ≫ Spc.{u}.toEHomStdSimplexZero)) := by
    rw [yonedaEquiv_symm_zero, comp_const]
  rw [hd, diagramVertex, Equiv.symm_apply_apply, (expIhom K _).nat]
  change (expSHom Δ[0] Spc.{u}).Φ (K ◁ stdSimplex.isTerminalObj₀.from B ≫
    uncurry (curry (fst K Δ[0] ≫ p ≫ Spc.{u}.toEHomStdSimplexZero))) = _
  rw [uncurry_curry, ← Category.assoc, ← Category.assoc, (expSHom Δ[0] _).nat]
  simp only [expSHom_toEHom, whiskerLeft_snd, whiskerLeft_fst_assoc, Category.assoc]

/-- The transposed legs, evaluated at an end `v` of the cone direction.
See more: Lurie, Higher Topos Theory, Definition 1.2.13.4.
Catalogue: none; auxiliary to ht-def-parametrized-spectra. -/
theorem flat_evVertex {B : SSet.{u + 1}}
    (Λ : B ⟶ (ihom K).obj (SimplicialCategory.sHom Δ[1] Spc.{u})) (v : Fin 2) :
    (expSHom Δ[0] Spc.{u}).Φ ((expIhom K _).Φ (Λ ≫ (ihom K).map (Spc.{u}.evVertex v))) =
      ((const (stdSimplex.obj₀Equiv.symm v) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ▷ (K ⊗ B)) ≫
        (expSHom Δ[1] Spc.{u}).Φ ((expIhom K _).Φ Λ) := by
  rw [← expSHom_evVertex, ← uncurry_comp_map]

/-- A map out of `Δ⁰` is the constant map at its vertex, read through Yoneda.
See more: Lurie, Higher Topos Theory, §1.1.5.
Catalogue: none; auxiliary to ht-def-parametrized-spectra. -/
theorem yonedaEquiv_symm_comp_app {X Y : SSet.{u + 1}} (x : X _⦋0⦌) (f : X ⟶ Y) :
    yonedaEquiv.symm x ≫ f = yonedaEquiv.symm (f.app _ x) := by
  apply yonedaEquiv.injective
  rw [yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

section Swap

variable (K)

/-- The rearrangement `Δ¹ ⊗ (C ⊗ (K ⊗ B)) ⟶ C ⊗ (K ⊗ (Δ¹ ⊗ B))`.
See more: Lurie, Higher Topos Theory, §1.1.5.
Catalogue: none; auxiliary to ht-def-parametrized-spectra. -/
def swapIn (C B : SSet.{u + 1}) : Δ[1] ⊗ (C ⊗ (K ⊗ B)) ⟶ C ⊗ (K ⊗ (Δ[1] ⊗ B)) :=
  lift (snd _ _ ≫ fst _ _)
    (lift (snd _ _ ≫ snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _ ≫ snd _ _)))

/-- The inverse rearrangement `C ⊗ (K ⊗ (Δ¹ ⊗ B)) ⟶ Δ¹ ⊗ (C ⊗ (K ⊗ B))`.
See more: Lurie, Higher Topos Theory, §1.1.5.
Catalogue: none; auxiliary to ht-def-parametrized-spectra. -/
def swapOut (C B : SSet.{u + 1}) : C ⊗ (K ⊗ (Δ[1] ⊗ B)) ⟶ Δ[1] ⊗ (C ⊗ (K ⊗ B)) :=
  lift (snd _ _ ≫ snd _ _ ≫ fst _ _)
    (lift (fst _ _) (lift (snd _ _ ≫ fst _ _) (snd _ _ ≫ snd _ _ ≫ snd _ _)))

variable {K}

/-- `swapOut` then `swapIn` is the identity.
See more: Lurie, Higher Topos Theory, §1.1.5.
Catalogue: none; auxiliary to ht-def-parametrized-spectra. -/
theorem swapOut_swapIn (C B : SSet.{u + 1}) : swapOut K C B ≫ swapIn K C B = 𝟙 _ := by
  ext n x <;> rfl

/-- `swapIn` then `swapOut` is the identity.
See more: Lurie, Higher Topos Theory, §1.1.5.
Catalogue: none; auxiliary to ht-def-parametrized-spectra. -/
theorem swapIn_swapOut (C B : SSet.{u + 1}) : swapIn K C B ≫ swapOut K C B = 𝟙 _ := by
  ext n x <;> rfl

/-- An end of `Δ¹`, moved inside by `swapIn`.
See more: Lurie, Higher Topos Theory, §1.1.5.
Catalogue: none; auxiliary to ht-def-parametrized-spectra. -/
theorem lift_swapIn (C B : SSet.{u + 1}) (v : Fin 2) :
    lift (const (stdSimplex.obj₀Equiv.symm v)) (𝟙 _) ≫ swapIn K C B =
      C ◁ (K ◁ lift (const (stdSimplex.obj₀Equiv.symm v)) (𝟙 B)) := by
  ext n x <;> rfl

/-- An end of `Δ¹`, moved outside by `swapOut`.
See more: Lurie, Higher Topos Theory, §1.1.5.
Catalogue: none; auxiliary to ht-def-parametrized-spectra. -/
theorem whisker_swapOut (C B : SSet.{u + 1}) (v : Fin 2) :
    C ◁ (K ◁ lift (const (stdSimplex.obj₀Equiv.symm v)) (𝟙 B)) ≫ swapOut K C B =
      lift (const (stdSimplex.obj₀Equiv.symm v)) (𝟙 _) := by
  ext n x <;> rfl

/-- `swapOut` is natural in the first factor.
See more: Lurie, Higher Topos Theory, §1.1.5.
Catalogue: none; auxiliary to ht-def-parametrized-spectra. -/
theorem whiskerRight_swapOut {C C' : SSet.{u + 1}} (B : SSet.{u + 1}) (f : C ⟶ C') :
    (f ▷ (K ⊗ (Δ[1] ⊗ B))) ≫ swapOut K C' B = swapOut K C B ≫ Δ[1] ◁ (f ▷ (K ⊗ B)) := by
  ext n x <;> rfl

/-- `swapIn` followed by the projections to `Δ¹ ⊗ B`.
See more: Lurie, Higher Topos Theory, §1.1.5.
Catalogue: none; auxiliary to ht-def-parametrized-spectra. -/
theorem swapIn_snd_snd (C B : SSet.{u + 1}) :
    swapIn K C B ≫ snd _ _ ≫ snd _ _ = Δ[1] ◁ (snd _ _ ≫ snd _ _) := by
  ext n x <;> rfl

end Swap

/-- An end of `Δ¹` commutes with whiskering.
See more: Lurie, Higher Topos Theory, §1.1.5.
Catalogue: none; auxiliary to ht-def-parametrized-spectra. -/
theorem lift_whiskerLeft {A A' : SSet.{u + 1}} (f : A' ⟶ A) (v : Fin 2) :
    lift (const (stdSimplex.obj₀Equiv.symm v)) (𝟙 A') ≫ Δ[1] ◁ f =
      f ≫ lift (const (stdSimplex.obj₀Equiv.symm v)) (𝟙 A) := by
  ext n x <;> rfl

/-- The contraction is natural in `A`.
See more: Lurie, Higher Topos Theory, Definition 1.2.12.1.
Catalogue: none; auxiliary to ht-def-parametrized-spectra. -/
theorem whisker_contract {A A' : SSet.{u + 1}} (f : A' ⟶ A) (g : A ⟶ Spc.{u}) :
    Δ[1] ◁ f ≫ contract g = contract (f ≫ g) :=
  eq_contract _ (by rw [← Category.assoc, lift_whiskerLeft, Category.assoc, contract_zero])
    (by rw [← Category.assoc, lift_whiskerLeft, Category.assoc, contract_one, comp_const])

/-- The contraction of the constant map at `Δ⁰` is constant.
See more: Lurie, Higher Topos Theory, Definition 1.2.12.1.
Catalogue: none; auxiliary to ht-def-parametrized-spectra. -/
theorem contract_const_pt (A : SSet.{u + 1}) :
    contract (const pt.{u} : A ⟶ Spc.{u}) = const pt.{u} :=
  (eq_contract _ (comp_const _ _) (comp_const _ _)).symm

/-- An end of `Δ¹` followed by an uncurried map is the evaluation there.
See more: Lurie, Higher Topos Theory, §1.1.5.
Catalogue: none; auxiliary to ht-def-parametrized-spectra. -/
theorem lift_const_uncurry {A Y : SSet.{u + 1}} (φ : A ⟶ (ihom Δ[1]).obj Y) (v : Fin 2) :
    lift (const (stdSimplex.obj₀Equiv.symm v)) (𝟙 A) ≫ uncurry φ =
      φ ≫ evalAt Y (stdSimplex.obj₀Equiv.symm v) := by
  rw [uncurry_eq, evalAt, ← Category.assoc, ← Category.assoc]
  congr 1

/-- The two ends of the uncurried simplex of a mapping space `Map(w, c)`.
See more: Lurie, Higher Topos Theory, §1.2.2.
Catalogue: none; auxiliary to ht-def-parametrized-spectra. -/
theorem homSpace_end {Q : SSet.{u + 1}} {w c : Q _⦋0⦌} {n : ℕ} (a : (homSpace Q w c) _⦋n⦌) :
    lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
        uncurry (yonedaEquiv.symm a ≫ pullback.fst _ _) = const w ∧
      lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫
        uncurry (yonedaEquiv.symm a ≫ pullback.fst _ _) = const c := by
  rw [lift_const_uncurry, lift_const_uncurry]
  exact ⟨(Category.assoc _ _ _).trans
      ((congrArg (yonedaEquiv.symm a ≫ ·) (homFst_evalAt_zero Q w c)).trans (comp_const _ _)),
    (Category.assoc _ _ _).trans
      ((congrArg (yonedaEquiv.symm a ≫ ·) (homFst_evalAt_one Q w c)).trans (comp_const _ _))⟩

variable {c : (coneSpace p) _⦋0⦌}

/-- The legs of a cone with apex `Δ⁰` over the constant diagram at `Δ⁰` are constant.
See more: Lurie, Higher Topos Theory, Definition 1.2.13.4.
Catalogue: none; auxiliary to ht-def-parametrized-spectra. -/
theorem legsFlat_of_apex (hp : p = const pt.{u}) (hca : coneApex c = pt.{u}) :
    legsFlat (yonedaEquiv.symm c) = const pt.{u} := by
  refine const_eq_of_ends ?_ ?_
  · have e : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (K ⊗ Δ[0])) =
        lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫
          ((const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ▷ _) := by
      ext n x <;> rfl
    rw [e, Category.assoc, legsFlat_zero, lift_snd_assoc, yonedaEquiv_symm_comp_app]
    change snd K Δ[0] ≫ yonedaEquiv.symm (coneApex c) = _
    rw [hca, yonedaEquiv_symm_zero, comp_const]
  · have e : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (K ⊗ Δ[0])) =
        lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫
          ((const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ▷ _) := by
      ext n x <;> rfl
    rw [e, Category.assoc, legsFlat_one, lift_snd_assoc, hp, comp_const, Category.id_comp]

/-- Two simplices of `Δ¹ ⊗ Δⁿ ⟶ Cone(p)` that agree at `0` and are constant at a cone `c` with
apex `Δ⁰` at `1` are equal.
See more: Lurie, Higher Topos Theory, Definition 1.2.13.4.
Catalogue: none; auxiliary to ht-def-parametrized-spectra. -/
theorem eq_of_ends_cone (hp : p = const pt.{u}) (hca : coneApex c = pt.{u}) {n : ℕ}
    {ψ ψ' : Δ[1] ⊗ Δ[n] ⟶ coneSpace p}
    (h0 : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ ψ =
      lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ ψ')
    (h1 : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ ψ = const c)
    (h1' : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ ψ' = const c) : ψ = ψ' := by
  have hconst : legsFlat (const c : (Δ[n] : SSet.{u + 1}) ⟶ coneSpace p) = const pt.{u} := by
    rw [← comp_const (stdSimplex.isTerminalObj₀.from _), ← yonedaEquiv_symm_zero, legsFlat_comp,
      legsFlat_of_apex hp hca, comp_const]
  refine pullback.hom_ext (fst_eq_of_legsFlat_eq ?_) ?_
  · have key : swapIn K Δ[1] Δ[n] ≫ legsFlat ψ = swapIn K Δ[1] Δ[n] ≫ legsFlat ψ' := by
      refine eq_of_ends ?_ ?_ ?_
      · rw [← Category.assoc, ← Category.assoc, lift_swapIn, ← legsFlat_comp, ← legsFlat_comp,
          h0]
      · rw [← Category.assoc, lift_swapIn, ← legsFlat_comp, h1, hconst]
      · rw [← Category.assoc, lift_swapIn, ← legsFlat_comp, h1', hconst]
    rw [← Category.id_comp (legsFlat ψ), ← Category.id_comp (legsFlat ψ'),
      ← swapOut_swapIn Δ[1] Δ[n], Category.assoc, Category.assoc, key]
  · refine eq_of_ends ?_ ?_ ?_
    · rw [← Category.assoc, ← Category.assoc, h0]
    · rw [← Category.assoc, h1, const_comp]
      exact congrArg const hca
    · rw [← Category.assoc, h1', const_comp]
      exact congrArg const hca

/-- Every mapping space into a cone with apex `Δ⁰` over the constant diagram at `Δ⁰` has at most
one simplex in each degree.
See more: Lurie, Higher Topos Theory, Definition 1.2.13.4.
Catalogue: none; auxiliary to ht-def-parametrized-spectra. -/
theorem homSpace_subsingleton (hp : p = const pt.{u}) (hca : coneApex c = pt.{u})
    (w : (coneSpace p) _⦋0⦌) (n : ℕ) : Subsingleton ((homSpace (coneSpace p) w c) _⦋n⦌) :=
  ⟨fun a b => by
    apply yonedaEquiv.symm.injective
    refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    apply uncurry_injective
    exact eq_of_ends_cone hp hca ((homSpace_end a).1.trans (homSpace_end b).1.symm)
      (homSpace_end a).2 (homSpace_end b).2⟩

/-- The legs of the edge from a cone `w` to the constant cone: the contraction of the legs of `w`
onto `Δ⁰`, transposed back.
See more: Lurie, Higher Topos Theory, Definition 1.2.13.4.
Catalogue: none; auxiliary to ht-def-parametrized-spectra. -/
def edgeLegs (w : (coneSpace p) _⦋0⦌) :
    Δ[1] ⊗ Δ[0] ⟶ (ihom K).obj (SimplicialCategory.sHom Δ[1] Spc.{u}) :=
  (expIhom K _).Φ.symm ((expSHom Δ[1] Spc.{u}).Φ.symm
    (swapOut K Δ[1] Δ[0] ≫ contract (legsFlat (yonedaEquiv.symm w))))

/-- The transposed legs of `edgeLegs w`.
See more: Lurie, Higher Topos Theory, Definition 1.2.13.4.
Catalogue: none; auxiliary to ht-def-parametrized-spectra. -/
theorem flat_edgeLegs (w : (coneSpace p) _⦋0⦌) :
    (expSHom Δ[1] Spc.{u}).Φ ((expIhom K _).Φ (edgeLegs w)) =
      swapOut K Δ[1] Δ[0] ≫ contract (legsFlat (yonedaEquiv.symm w)) := by
  rw [edgeLegs, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The apex of the edge from a cone `w` to the constant cone: the contraction of the apex.
See more: Lurie, Higher Topos Theory, Definition 1.2.13.4.
Catalogue: none; auxiliary to ht-def-parametrized-spectra. -/
def edgeApex (w : (coneSpace p) _⦋0⦌) : Δ[1] ⊗ Δ[0] ⟶ Spc.{u} :=
  contract (yonedaEquiv.symm (coneApex w))

/-- The legs and the apex of the edge fit: a map into the cone space.
See more: Lurie, Higher Topos Theory, Definition 1.2.13.4.
Catalogue: none; auxiliary to ht-def-parametrized-spectra. -/
theorem edge_condition (hp : p = const pt.{u}) (w : (coneSpace p) _⦋0⦌) :
    edgeLegs w ≫ lift ((ihom K).map (Spc.{u}.evVertex 0)) ((ihom K).map (Spc.{u}.evVertex 1)) =
      edgeApex w ≫ lift (curry (snd K Spc.{u} ≫ Spc.{u}.toEHomStdSimplexZero))
        (const (diagramVertex (p ≫ Spc.{u}.toEHomStdSimplexZero))) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, lift_fst, Category.assoc, lift_fst]
    apply (expIhom K _).Φ.injective
    apply (expSHom Δ[0] _).Φ.injective
    rw [flat_evVertex, flat_apex, flat_edgeLegs, ← Category.assoc, whiskerRight_swapOut,
      Category.assoc, whisker_contract, legsFlat_zero]
    rw [← Category.id_comp (snd _ _ ≫ snd _ _ ≫ edgeApex w), ← swapOut_swapIn Δ[0] Δ[0],
      Category.assoc]
    congr 1
    rw [show swapIn K Δ[0] Δ[0] ≫ snd _ _ ≫ snd _ _ ≫ edgeApex w =
        (swapIn K Δ[0] Δ[0] ≫ snd _ _ ≫ snd _ _) ≫ edgeApex w by simp only [Category.assoc],
      swapIn_snd_snd, edgeApex, whisker_contract]
    simp only [Category.assoc, yonedaEquiv_symm_comp_app]
    rfl
  · rw [Category.assoc, lift_snd, Category.assoc, lift_snd, comp_const]
    apply (expIhom K _).Φ.injective
    apply (expSHom Δ[0] _).Φ.injective
    rw [flat_evVertex, flat_diagram, flat_edgeLegs, ← Category.assoc, whiskerRight_swapOut,
      Category.assoc, whisker_contract, legsFlat_one, hp, comp_const, comp_const, comp_const,
      contract_const_pt, comp_const]
    exact (comp_const _ _).symm

/-- The edge of the cone space from a cone `w` to the constant cone.
See more: Lurie, Higher Topos Theory, Definition 1.2.13.4.
Catalogue: none; auxiliary to ht-def-parametrized-spectra. -/
def edgeMap (hp : p = const pt.{u}) (w : (coneSpace p) _⦋0⦌) : Δ[1] ⊗ Δ[0] ⟶ coneSpace p :=
  pullback.lift (edgeLegs w) (edgeApex w) (edge_condition hp w)

/-- The edge starts at `w`.
See more: Lurie, Higher Topos Theory, Definition 1.2.13.4.
Catalogue: none; auxiliary to ht-def-parametrized-spectra. -/
theorem edgeMap_zero (hp : p = const pt.{u}) (w : (coneSpace p) _⦋0⦌) :
    lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ edgeMap hp w = const w := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, edgeMap, pullback.lift_fst]
    apply (expIhom K _).Φ.injective
    apply (expSHom Δ[1] _).Φ.injective
    rw [(expIhom K _).nat, (expSHom Δ[1] _).nat, flat_edgeLegs, ← Category.assoc,
      whisker_swapOut, contract_zero]
    change _ = legsFlat (const w)
    rw [← yonedaEquiv_symm_zero]
  · rw [Category.assoc, edgeMap, pullback.lift_snd, edgeApex, contract_zero,
      yonedaEquiv_symm_zero, const_comp]
    rfl

/-- The edge ends at a cone `c` with apex `Δ⁰`.
See more: Lurie, Higher Topos Theory, Definition 1.2.13.4.
Catalogue: none; auxiliary to ht-def-parametrized-spectra. -/
theorem edgeMap_one (hp : p = const pt.{u}) (hca : coneApex c = pt.{u})
    (w : (coneSpace p) _⦋0⦌) :
    lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ edgeMap hp w = const c := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, edgeMap, pullback.lift_fst]
    apply (expIhom K _).Φ.injective
    apply (expSHom Δ[1] _).Φ.injective
    rw [(expIhom K _).nat, (expSHom Δ[1] _).nat, flat_edgeLegs, ← Category.assoc,
      whisker_swapOut, contract_one]
    change _ = legsFlat (const c)
    rw [← yonedaEquiv_symm_zero, legsFlat_of_apex hp hca]
  · rw [Category.assoc, edgeMap, pullback.lift_snd, edgeApex, contract_one, const_comp]
    exact (congrArg const hca).symm

/-- The vertex of `Map(w, c)` of the edge from `w` to a cone `c` with apex `Δ⁰`.
See more: Lurie, Higher Topos Theory, Definition 1.2.13.4.
Catalogue: none; auxiliary to ht-def-parametrized-spectra. -/
def homSpaceVertex (hp : p = const pt.{u}) (hca : coneApex c = pt.{u})
    (w : (coneSpace p) _⦋0⦌) : (homSpace (coneSpace p) w c) _⦋0⦌ :=
  yonedaEquiv (pullback.lift (curry (edgeMap hp w)) (𝟙 _) (by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.id_comp, lift_fst]
      change curry (edgeMap hp w) ≫ evalAt _ (stdSimplex.obj₀Equiv.symm 0) = const w
      rw [← lift_const_uncurry, uncurry_curry, edgeMap_zero]
    · rw [Category.assoc, lift_snd, Category.id_comp, lift_snd]
      change curry (edgeMap hp w) ≫ evalAt _ (stdSimplex.obj₀Equiv.symm 1) = const c
      rw [← lift_const_uncurry, uncurry_curry, edgeMap_one hp hca]))

/-- Over the constant diagram at `Δ⁰`, every cone with apex `Δ⁰` is a limit cone.
See more: Lurie, Higher Topos Theory, Definition 1.2.13.4.
Catalogue: none; auxiliary to ht-def-parametrized-spectra. -/
theorem isLimitCone_of_apex (hp : p = const pt.{u}) (hca : coneApex c = pt.{u}) :
    IsLimitCone c := fun w =>
  trivialFibrations_toUnit_of_subsingleton (homSpaceVertex hp hca w)
    (homSpace_subsingleton hp hca w)

/-- A map into `S` whose simplices all have only `Δ⁰` as vertices is constant at `Δ⁰`.
See more: Lurie, Higher Topos Theory, §1.1.5.
Catalogue: none; auxiliary to ht-def-parametrized-spectra. -/
theorem eq_const_pt_of_obj {A : SSet.{u + 1}} (f : A ⟶ Spc.{u})
    (h : ∀ (m : ℕ) (x : A _⦋m⦌) (j : Fin (m + 1)), (f.app _ x).obj ⟨⟨j⟩⟩ = ptK.{u}) :
    f = const pt.{u} := by
  ext ⟨n⟩ x
  induction n using SimplexCategory.rec with
  | _ m => exact eq_of_obj_pt _ _ (h m x) fun _ => rfl

/-- The legs of the constant cone at `Δ⁰`.
See more: Lurie, Higher Topos Theory, Definition 1.2.13.4.
Catalogue: none; auxiliary to ht-def-parametrized-spectra. -/
def ptConeLegs : (Δ[0] : SSet.{u + 1}) ⟶ (ihom K).obj (SimplicialCategory.sHom Δ[1] Spc.{u}) :=
  (expIhom K _).Φ.symm ((expSHom Δ[1] Spc.{u}).Φ.symm (const pt.{u}))

/-- The legs and the apex of the constant cone fit.
See more: Lurie, Higher Topos Theory, Definition 1.2.13.4.
Catalogue: none; auxiliary to ht-def-parametrized-spectra. -/
theorem ptCone_condition (hp : p = const pt.{u}) :
    ptConeLegs ≫ lift ((ihom K).map (Spc.{u}.evVertex 0)) ((ihom K).map (Spc.{u}.evVertex 1)) =
      (const pt.{u} : (Δ[0] : SSet.{u + 1}) ⟶ Spc.{u}) ≫
        lift (curry (snd K Spc.{u} ≫ Spc.{u}.toEHomStdSimplexZero))
          (const (diagramVertex (p ≫ Spc.{u}.toEHomStdSimplexZero))) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, lift_fst, Category.assoc, lift_fst]
    apply (expIhom K _).Φ.injective
    apply (expSHom Δ[0] _).Φ.injective
    rw [flat_evVertex, flat_apex, ptConeLegs, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      comp_const, comp_const, comp_const]
  · rw [Category.assoc, lift_snd, Category.assoc, lift_snd, comp_const]
    apply (expIhom K _).Φ.injective
    apply (expSHom Δ[0] _).Φ.injective
    rw [flat_evVertex, flat_diagram, ptConeLegs, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      hp, comp_const, comp_const, comp_const]

/-- The constant cone at `Δ⁰` over the constant diagram at `Δ⁰`.
See more: Lurie, Higher Topos Theory, Definition 1.2.13.4.
Catalogue: none; auxiliary to ht-def-parametrized-spectra. -/
def ptCone (hp : p = const pt.{u}) : (coneSpace p) _⦋0⦌ :=
  yonedaEquiv (pullback.lift ptConeLegs (const pt.{u}) (ptCone_condition hp))

/-- The apex of the constant cone is `Δ⁰`.
See more: Lurie, Higher Topos Theory, Definition 1.2.13.4.
Catalogue: none; auxiliary to ht-def-parametrized-spectra. -/
theorem coneApex_ptCone (hp : p = const pt.{u}) : coneApex (ptCone hp) = pt.{u} := by
  rw [coneApex, ptCone, ← yonedaEquiv_comp, pullback.lift_snd, ← yonedaEquiv_symm_zero,
    Equiv.apply_symm_apply]

/-- The constant cone at `Δ⁰` is a limit cone: `Δ⁰` is the limit of the constant diagram at `Δ⁰`.
See more: Lurie, Higher Topos Theory, Definition 1.2.13.4.
Catalogue: none; auxiliary to ht-def-parametrized-spectra. -/
theorem isLimitCone_ptCone (hp : p = const pt.{u}) : IsLimitCone (ptCone hp) :=
  isLimitCone_of_apex hp (coneApex_ptCone hp)

/-- The naturality squares of the constant cone are constant at `Δ⁰`.
See more: Lurie, Higher Topos Theory, Definition 1.2.13.4.
Catalogue: none; auxiliary to ht-def-parametrized-spectra. -/
theorem coneSquare_ptCone (hp : p = const pt.{u}) (e : Δ[1] ⟶ K) :
    coneSquare (ptCone hp) e = const pt.{u} := by
  have h : coneSquare (ptCone hp) e = Δ[1] ◁ lift e (stdSimplex.isTerminalObj₀.from _) ≫
      legsFlat (yonedaEquiv.symm (ptCone hp)) := by
    have hl : yonedaEquiv.symm (coneLegs (ptCone hp)) =
        yonedaEquiv.symm (ptCone hp) ≫ pullback.fst _ _ := by
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rfl
    unfold coneSquare legsFlat
    show (expSHom Δ[1] Spc.{u}).Φ (_ ≫ (expIhom _ _).Φ _) = _
    rw [(expSHom _ _).nat]
    exact congrArg (fun t => Δ[1] ◁ lift e (stdSimplex.isTerminalObj₀.from _) ≫
      (expSHom Δ[1] Spc.{u}).Φ ((expIhom K _).Φ t)) hl
  rw [h, legsFlat_of_apex hp (coneApex_ptCone hp), comp_const]

end ConeOverPoint

namespace ConeOverPoint

open SSet ContractToPoint

/-- The cospan `Δ⁰ ⟶ Δ⁰ ⟵ Δ⁰` of the degenerate edges is constant at `Δ⁰`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 4.3.8.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460;
Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144.
Catalogue: none; auxiliary to ht-def-parametrized-spectra. -/
theorem hornCospan_id_pt : hornCospan (Edge.id pt.{u}) (Edge.id pt.{u}) = const pt.{u} := by
  apply horn₂₂.isPushout.hom_ext
  · rw [hornCospan, IsPushout.inl_desc, comp_const]
    exact eq_const_pt_of_obj _ fun _ _ _ => rfl
  · rw [hornCospan, IsPushout.inr_desc, comp_const]
    exact eq_const_pt_of_obj _ fun _ _ _ => rfl

/-- In `S`, a square all of whose corners are `Δ⁰` (two triangles with only `Δ⁰` as vertices) is
a pullback square: `Δ⁰ ≃ Δ⁰ ×_{Δ⁰} Δ⁰`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 4.3.8.
See more: Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, Definition 5.2.23;
Leinster, Basic Category Theory, arXiv:1612.09375, Definition 5.1.16.
Catalogue: none; auxiliary to ht-def-parametrized-spectra. -/
theorem isPullbackSquareOf_pt (s₁ s₂ : Spc.{u} _⦋2⦌) (h₁ : ∀ j, s₁.obj ⟨⟨j⟩⟩ = ptK.{u})
    (h₂ : ∀ j, s₂.obj ⟨⟨j⟩⟩ = ptK.{u}) : IsPullbackSquareOf Spc.{u} s₁ s₂ := by
  refine ⟨pt, pt, pt, pt, Edge.id pt, Edge.id pt, Edge.id pt, Edge.id pt, Edge.id pt,
    Edge.CompStruct.idCompId pt, Edge.CompStruct.idCompId pt,
    eq_of_obj_pt _ _ (fun _ => rfl) h₁, eq_of_obj_pt _ _ (fun _ => rfl) h₂, ?_⟩
  refine ⟨ptCone hornCospan_id_pt, ?_, ?_, ?_, ?_, isLimitCone_ptCone hornCospan_id_pt⟩ <;>
  · rw [coneSquare_ptCone]
    exact eq_of_obj_pt _ _ (fun _ => rfl) fun _ => rfl

end ConeOverPoint
