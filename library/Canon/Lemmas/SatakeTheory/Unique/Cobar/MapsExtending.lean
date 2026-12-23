import Canon.Lemmas.HigherCat.DeltaPowerPush
import Canon.Lemmas.InfinityCat.BimoduleCategory
import Canon.Lemmas.InfinityCat.RelativelyInitial

/-!
# Maps over a base that are given on a part

The maps `R ⟶ A` over `N` that are a given map `j` on a part `B` of `R` form a simplicial set, with
the transformations that are constant on `B`.  It is a quasicategory when `A ⟶ N` is an inner
fibration, and maps and transformations over `N` and under `B` act on it by precomposition.

## Main definitions

* `SatakeTheory.MapsExtending i p q j`, with `family`, `lift`, `vertex` and `precomp`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat

noncomputable section

namespace SatakeTheory

variable {B R R' N A Q Q' : SSet.{u}}

/-- The simplices of the maps `R ⟶ A` that lie over `p` and are `j` on `B`. -/
def mapsExtending (i : B ⟶ R) (p : R ⟶ N) (q : A ⟶ N) (j : B ⟶ A) :
    ((ihom R).obj A).Subcomplex :=
  sections q p ⊓ fibre ((MonoidalClosed.pre i).app A) (homVertexEquiv B A j)

/-- **The maps `R ⟶ A` over `N` that are `j` on `B`**, with the transformations that are constant
on `B`. -/
abbrev MapsExtending (i : B ⟶ R) (p : R ⟶ N) (q : A ⟶ N) (j : B ⟶ A) : SSet.{u} :=
  (mapsExtending i p q j : SSet.{u})

namespace MapsExtending

variable {i : B ⟶ R} {i' : B ⟶ R'} {p : R ⟶ N} {p' : R' ⟶ N} {q : A ⟶ N} {j : B ⟶ A}

variable (i p q j) in
/-- The universal family of maps. -/
def family : R ⊗ MapsExtending i p q j ⟶ A :=
  MonoidalClosed.uncurry (mapsExtending i p q j).ι

/-- The universal family lies over the base. -/
theorem family_comp : family i p q j ≫ q = fst _ _ ≫ p :=
  uncurry_sections_comp (Subcomplex.homOfLE (inf_le_left : mapsExtending i p q j ≤ sections q p))

/-- A family of maps is constant when it is a constant map. -/
theorem curry_fst (j : B ⟶ A) :
    MonoidalClosed.curry (fst B Q ≫ j) = SSet.const (homVertexEquiv B A j) := by
  ext m t
  apply Functor.functorHom_ext
  intro Y f
  rfl

/-- The universal family is the given map on `B`. -/
theorem family_base : i ▷ _ ≫ family i p q j = fst _ _ ≫ j := by
  refine MonoidalClosed.curry_injective ?_
  rw [curry_fst, ← MonoidalClosed.curry_pre_app, family, MonoidalClosed.curry_uncurry]
  have h := fibre_ι_comp ((MonoidalClosed.pre i).app A) (homVertexEquiv B A j)
  exact (congrArg (Subcomplex.homOfLE (inf_le_right : mapsExtending i p q j ≤ _) ≫ ·) h).trans
    (comp_const _ _)

/-- Families of maps are equal when the maps of two variables are. -/
theorem hom_ext {g g' : Q ⟶ MapsExtending i p q j}
    (h : R ◁ g ≫ family i p q j = R ◁ g' ≫ family i p q j) : g = g' := by
  refine (cancel_mono (mapsExtending i p q j).ι).1 (MonoidalClosed.uncurry_injective ?_)
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left]
  exact h

theorem range_curry_le (f : R ⊗ Q ⟶ A) (hq : f ≫ q = fst R Q ≫ p)
    (hj : i ▷ Q ≫ f = fst B Q ≫ j) :
    Subcomplex.range (MonoidalClosed.curry f) ≤ mapsExtending i p q j :=
  le_inf (range_le_fibre _ _ _ (by rw [← MonoidalClosed.curry_natural_right, hq, curry_fst]))
    (range_le_fibre _ _ _ (by rw [MonoidalClosed.curry_pre_app, hj, curry_fst]))

/-- The family of maps given by a map of two variables. -/
def lift (f : R ⊗ Q ⟶ A) (hq : f ≫ q = fst R Q ≫ p) (hj : i ▷ Q ≫ f = fst B Q ≫ j) :
    Q ⟶ MapsExtending i p q j :=
  Subcomplex.lift (MonoidalClosed.curry f) (range_curry_le f hq hj)

@[reassoc]
theorem whiskerLeft_lift (f : R ⊗ Q ⟶ A) (hq : f ≫ q = fst R Q ≫ p)
    (hj : i ▷ Q ≫ f = fst B Q ≫ j) : R ◁ lift f hq hj ≫ family i p q j = f := by
  rw [family, ← MonoidalClosed.uncurry_natural_left, lift, Subcomplex.lift_ι,
    MonoidalClosed.uncurry_curry]

/-- A map over the base that is the given one on `B`, as a vertex. -/
def vertex (Φ : R ⟶ A) (hq : Φ ≫ q = p) (hj : i ≫ Φ = j) : (MapsExtending i p q j) _⦋0⦌ :=
  ⟨homVertexEquiv R A Φ, (vertex_mem_fibre_iff _ _ _).2 (by rw [← hq]; rfl),
    (vertex_mem_fibre_iff _ _ _).2 (by rw [← hj]; rfl)⟩

/-- Maps over an inner fibration that are given on a part form a quasicategory. -/
instance quasicategory [InnerFibration q] : Quasicategory (MapsExtending i p q j) := by
  have h := quasicategory_fibre_inf_fibre_pre i i q (homVertexEquiv R N p) (homVertexEquiv B A j)
    (homVertexEquiv B A j)
  rwa [inf_assoc, inf_idem] at h

variable {P : SSet.{u}}

variable (q j) in
/-- **Precomposition with a family of maps** over the base and under `B`. -/
def precomp (h : R' ⊗ P ⟶ R) (hp : h ≫ p = fst R' P ≫ p') (hB : i' ▷ P ≫ h = fst B P ≫ i) :
    MapsExtending i p q j ⊗ P ⟶ MapsExtending i' p' q j :=
  lift (CartesianMonoidalCategory.lift (R' ◁ snd _ _ ≫ h) (snd _ _ ≫ fst _ _) ≫ family i p q j)
    (by rw [Category.assoc, family_comp, lift_fst_assoc, Category.assoc, hp, whiskerLeft_fst_assoc])
    (by
      have e : i' ▷ (MapsExtending i p q j ⊗ P) ≫
          CartesianMonoidalCategory.lift (R' ◁ snd _ _ ≫ h) (snd _ _ ≫ fst _ _) =
          B ◁ fst _ _ ≫ i ▷ _ := CartesianMonoidalCategory.hom_ext _ _ (by
        rw [Category.assoc, lift_fst, ← whisker_exchange_assoc, hB, whiskerLeft_fst_assoc,
          Category.assoc, whiskerRight_fst, whiskerLeft_fst_assoc]) (by simp)
      rw [reassoc_of% e, family_base, whiskerLeft_fst_assoc])

variable (q j) in
/-- Precomposition with a map over the base and under `B`. -/
def precompMap (s : R' ⟶ R) (hp : s ≫ p = p') (hB : i' ≫ s = i) :
    MapsExtending i p q j ⟶ MapsExtending i' p' q j :=
  lift (s ▷ _ ≫ family i p q j) (by rw [Category.assoc, family_comp, whiskerRight_fst_assoc, hp])
    (by rw [← comp_whiskerRight_assoc, hB, family_base])

/-- A constant family of maps. -/
theorem whiskerLeft_const (Φ : R ⟶ A) (hq : Φ ≫ q = p) (hj : i ≫ Φ = j) :
    R ◁ (SSet.const (vertex Φ hq hj) : Q ⟶ _) ≫ family i p q j = fst R Q ≫ Φ := by
  refine MonoidalClosed.curry_injective ?_
  rw [curry_fst, family, ← MonoidalClosed.uncurry_natural_left, MonoidalClosed.curry_uncurry,
    const_comp]
  rfl

/-- The family of restricted maps. -/
theorem whiskerLeft_precomp (h : R' ⊗ P ⟶ R) (hp : h ≫ p = fst R' P ≫ p')
    (hB : i' ▷ P ≫ h = fst B P ≫ i) :
    R' ◁ precomp q j h hp hB ≫ family i' p' q j =
      CartesianMonoidalCategory.lift (R' ◁ snd _ _ ≫ h) (snd _ _ ≫ fst _ _) ≫ family i p q j :=
  whiskerLeft_lift _ _ _

/-- The value of the universal family at a restricted map. -/
theorem family_precomp (h : R' ⊗ P ⟶ R) (hp : h ≫ p = fst R' P ≫ p')
    (hB : i' ▷ P ≫ h = fst B P ≫ i) {d : SimplexCategoryᵒᵖ} (r : R'.obj d)
    (z : (MapsExtending i p q j).obj d) (t : P.obj d) :
    (family i' p' q j).app d (r, (precomp q j h hp hB).app d (z, t)) =
      (family i p q j).app d (h.app d (r, t), z) :=
  congrArg (fun f : R' ⊗ (MapsExtending i p q j ⊗ P) ⟶ A => f.app d (r, z, t))
    (whiskerLeft_precomp h hp hB)

/-- Precomposition of one map with a family. -/
theorem const_precomp (h : R' ⊗ P ⟶ R) (hp : h ≫ p = fst R' P ≫ p')
    (hB : i' ▷ P ≫ h = fst B P ≫ i) {Φ : R ⟶ A} (hΦ : Φ ≫ q = p) (hΦj : i ≫ Φ = j) :
    CartesianMonoidalCategory.lift (SSet.const (vertex Φ hΦ hΦj)) (𝟙 P) ≫ precomp q j h hp hB =
      lift (h ≫ Φ) (by rw [Category.assoc, hΦ, hp]) (by rw [reassoc_of% hB, hΦj]) := by
  refine hom_ext ?_
  have e : R' ◁ CartesianMonoidalCategory.lift (SSet.const (vertex Φ hΦ hΦj)) (𝟙 P) ≫
      CartesianMonoidalCategory.lift (R' ◁ snd _ _ ≫ h) (snd _ _ ≫ fst _ _) =
      CartesianMonoidalCategory.lift h (𝟙 _) ≫ R ◁ SSet.const (vertex Φ hΦ hΦj) :=
    CartesianMonoidalCategory.hom_ext _ _ (by
      rw [Category.assoc, lift_fst, ← MonoidalCategory.whiskerLeft_comp_assoc, lift_snd,
        MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.assoc, whiskerLeft_fst,
        lift_fst]) (by
      rw [Category.assoc, lift_snd, whiskerLeft_snd_assoc, lift_fst, comp_const, Category.assoc,
        whiskerLeft_snd, comp_const, comp_const])
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_precomp, reassoc_of% e,
    whiskerLeft_const, lift_fst_assoc, whiskerLeft_lift]

/-- The family of composites with a map. -/
theorem whiskerLeft_precompMap (s : R' ⟶ R) (hp : s ≫ p = p') (hB : i' ≫ s = i) :
    R' ◁ precompMap q j s hp hB ≫ family i' p' q j = s ▷ _ ≫ family i p q j :=
  whiskerLeft_lift _ _ _

/-- The value of the universal family at the composite with a map. -/
theorem family_precompMap (s : R' ⟶ R) (hp : s ≫ p = p') (hB : i' ≫ s = i)
    {d : SimplexCategoryᵒᵖ} (r : R'.obj d) (z : (MapsExtending i p q j).obj d) :
    (family i' p' q j).app d (r, (precompMap q j s hp hB).app d z) =
      (family i p q j).app d (s.app d r, z) :=
  congrArg (fun f : R' ⊗ MapsExtending i p q j ⟶ A => f.app d (r, z))
    (whiskerLeft_precompMap s hp hB)

/-- Composition of a family of maps with a map. -/
theorem lift_precompMap (f : R ⊗ Q ⟶ A) (hq : f ≫ q = fst R Q ≫ p) (hj : i ▷ Q ≫ f = fst B Q ≫ j)
    (s : R' ⟶ R) (hp : s ≫ p = p') (hB : i' ≫ s = i) :
    lift f hq hj ≫ precompMap q j s hp hB =
      lift (s ▷ Q ≫ f) (by rw [Category.assoc, hq, whiskerRight_fst_assoc, hp])
        (by rw [← comp_whiskerRight_assoc, hB, hj]) := by
  refine hom_ext ?_
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_precompMap,
    whisker_exchange_assoc, whiskerLeft_lift, whiskerLeft_lift]

/-- Composition of a map with a map. -/
theorem precompMap_vertex (s : R' ⟶ R) (hp : s ≫ p = p') (hB : i' ≫ s = i) {Φ : R ⟶ A}
    (hΦ : Φ ≫ q = p) (hΦj : i ≫ Φ = j) :
    (precompMap q j s hp hB).app _ (vertex Φ hΦ hΦj) =
      vertex (s ≫ Φ) (by rw [Category.assoc, hΦ, hp]) (by rw [← Category.assoc, hB, hΦj]) := by
  refine SSet.yonedaEquiv.symm.injective (hom_ext ?_)
  rw [← yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_zero,
    whiskerLeft_const, MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_precompMap,
    whisker_exchange_assoc, whiskerLeft_const, whiskerRight_fst_assoc]

/-- Every vertex is a map over the base that is the given one on `B`. -/
theorem exists_eq_vertex (y : MapsExtending i p q j _⦋0⦌) :
    ∃ (Φ : R ⟶ A) (hΦ : Φ ≫ q = p) (hΦj : i ≫ Φ = j), y = vertex Φ hΦ hΦj := by
  obtain ⟨Φ, hΦ⟩ := (homVertexEquiv R A).surjective y.1
  refine ⟨Φ, (homVertexEquiv R N).injective ?_, (homVertexEquiv B A).injective ?_,
    Subtype.ext hΦ.symm⟩
  · exact (congrArg (((ihom R).map q).app _) hΦ).trans ((vertex_mem_fibre_iff _ _ _).1 y.2.1)
  · exact (congrArg (((MonoidalClosed.pre i).app A).app _) hΦ).trans
      ((vertex_mem_fibre_iff _ _ _).1 y.2.2)

/-- A homotopy over the base that is constant on `B`, as an edge. -/
def edge (h : R ⊗ Δ[1] ⟶ A) (hq : h ≫ q = fst R Δ[1] ≫ p) (hj : i ▷ Δ[1] ≫ h = fst B Δ[1] ≫ j) :
    (MapsExtending i p q j) _⦋1⦌ :=
  SSet.yonedaEquiv (lift h hq hj)

variable {h : R ⊗ Δ[1] ⟶ A} {hq : h ≫ q = fst R Δ[1] ≫ p} {hj : i ▷ Δ[1] ≫ h = fst B Δ[1] ≫ j}
  {Φ : R ⟶ A} {hΦ : Φ ≫ q = p} {hΦj : i ≫ Φ = j}

/-- The source of the edge of a homotopy. -/
theorem edge_src (h₀ : ι₀ ≫ h = Φ) :
    (MapsExtending i p q j).δ 1 (edge h hq hj) = vertex Φ hΦ hΦj := by
  refine SSet.yonedaEquiv.symm.injective (hom_ext ?_)
  rw [← SSet.stdSimplex.δ_comp_yonedaEquiv_symm, edge, Equiv.symm_apply_apply,
    SSet.yonedaEquiv_symm_zero, whiskerLeft_const, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, whiskerLeft_lift, ← h₀, ← Category.assoc]
  refine congrArg (· ≫ h) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
  rw [whiskerLeft_snd, SSet.stdSimplex.δ_one_eq_const]
  rfl

/-- The target of the edge of a homotopy. -/
theorem edge_tgt (h₁ : ι₁ ≫ h = Φ) :
    (MapsExtending i p q j).δ 0 (edge h hq hj) = vertex Φ hΦ hΦj := by
  refine SSet.yonedaEquiv.symm.injective (hom_ext ?_)
  rw [← SSet.stdSimplex.δ_comp_yonedaEquiv_symm, edge, Equiv.symm_apply_apply,
    SSet.yonedaEquiv_symm_zero, whiskerLeft_const, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, whiskerLeft_lift, ← h₁, ← Category.assoc]
  refine congrArg (· ≫ h) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
  rw [whiskerLeft_snd, SSet.stdSimplex.δ_zero_eq_const]
  rfl

end MapsExtending

end SatakeTheory

end
