import Canon.Lemmas.InfinityCat.MapEdges
import Canon.Lemmas.InfinityCat.Monadicity.FamilyCalculus
import Canon.Lemmas.SatakeTheory.HeckeAssembly.TransportFamilies

/-!
# The homotopy categories of families

The families of objects of a quasicategory with a simplicial set of parameters form a category,
whose arrows are the homotopy classes of natural transformations.  Maps of the quasicategories,
maps of the parameters and further parameters give functors of these categories.  Transports along
an edge of the base of a coCartesian fibration can be cancelled there.

## Main definitions

* `SatakeTheory.FamilyHo K X`: the category of families.
* `SatakeTheory.postHom`, `SatakeTheory.preHom`, `SatakeTheory.whiskerHom`: the functors on arrows.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  InfinityCat.MapEdge InfinityCat.TwoCells SimplicialCategory

noncomputable section

namespace SatakeTheory

variable {K K' X Y D : SSet.{u}}

variable (K X) in
/-- The category of families of objects of `X` with parameters in `K`. -/
abbrev FamilyHo : Type u :=
  ((truncation 2).obj (sHom K X)).HomotopyCategory

/-- A family as an object. -/
abbrev famObj (f : K ⟶ X) : FamilyHo K X :=
  Truncated.HomotopyCategory.mk (mapVertex f)

variable (K) in
/-- Composition of families with a map. -/
def postMap (F : X ⟶ Y) : sHom K X ⟶ sHom K Y where
  app n := ↾fun s =>
    { app := fun m φ => s.app m φ ≫ F.app m
      naturality := fun {m m'} ψ φ => by
        rw [← Category.assoc, s.naturality ψ φ, Category.assoc, F.naturality, Category.assoc] }

variable (X) in
/-- Restriction of the parameters of families. -/
def preMap (k : K' ⟶ K) : sHom K X ⟶ sHom K' X where
  app n := ↾fun s =>
    { app := fun m φ => k.app m ≫ s.app m φ
      naturality := fun {m m'} ψ φ => by
        rw [← Category.assoc, k.naturality, Category.assoc, s.naturality ψ φ, Category.assoc] }

variable (K X D) in
/-- Families with a further parameter, which is kept as a second component. -/
def whiskerMap : sHom K X ⟶ sHom (K ⊗ D) (X ⊗ D) where
  app n := ↾fun s =>
    { app := fun m φ => ↾fun x => (s.app m φ x.1, x.2)
      naturality := fun {m m'} ψ φ => by
        ext x
        refine Prod.ext ?_ rfl
        exact ConcreteCategory.congr_hom (s.naturality ψ φ) x.1 }

variable {f g j : K ⟶ X}

section Post

variable (F : X ⟶ Y) {f' g' j' : K ⟶ Y} (ef : f ≫ F = f') (eg : g ≫ F = g') (ej : j ≫ F = j')

/-- A map applied to the class of a transformation. -/
def postHom (κ : famObj f ⟶ famObj g) : famObj f' ⟶ famObj g' :=
  ef ▸ eg ▸ (Truncated.mapHomotopyCategory ((truncation 2).map (postMap K F))).map κ

theorem postHom_cls {h : K ⊗ Δ[1] ⟶ X} (h₀ : ι₀ ≫ h = f) (h₁ : ι₁ ≫ h = g) :
    postHom F ef eg (cls h h₀ h₁) =
      cls (h ≫ F) (by rw [← Category.assoc, h₀, ef]) (by rw [← Category.assoc, h₁, eg]) := by
  subst ef eg
  rfl

theorem postHom_comp (κ : famObj f ⟶ famObj g) (κ' : famObj g ⟶ famObj j) :
    postHom F ef ej (κ ≫ κ') = postHom F ef eg κ ≫ postHom F eg ej κ' := by
  subst ef eg ej
  exact Functor.map_comp _ _ _

theorem postHom_id : postHom F ef ef (𝟙 (famObj f)) = 𝟙 _ := by
  subst ef
  exact CategoryTheory.Functor.map_id _ _

instance (κ : famObj f ⟶ famObj g) [IsIso κ] : IsIso (postHom F ef eg κ) := by
  subst ef eg
  exact Functor.map_isIso _ _

theorem postHom_inv (κ : famObj f ⟶ famObj g) [IsIso κ] :
    postHom F eg ef (inv κ) = inv (postHom F ef eg κ) := by
  subst ef eg
  exact Functor.map_inv _ _

end Post

section Pre

variable (k : K' ⟶ K) {f' g' j' : K' ⟶ X} (ef : k ≫ f = f') (eg : k ≫ g = g') (ej : k ≫ j = j')

/-- The class of a transformation, restricted along a map of the parameters. -/
def preHom (κ : famObj f ⟶ famObj g) : famObj f' ⟶ famObj g' :=
  ef ▸ eg ▸ (Truncated.mapHomotopyCategory ((truncation 2).map (preMap X k))).map κ

theorem preHom_cls {h : K ⊗ Δ[1] ⟶ X} (h₀ : ι₀ ≫ h = f) (h₁ : ι₁ ≫ h = g) :
    preHom k ef eg (cls h h₀ h₁) =
      cls (k ▷ Δ[1] ≫ h) (by rw [ι₀_comp_assoc, h₀, ef]) (by rw [ι₁_comp_assoc, h₁, eg]) := by
  subst ef eg
  rfl

theorem preHom_comp (κ : famObj f ⟶ famObj g) (κ' : famObj g ⟶ famObj j) :
    preHom k ef ej (κ ≫ κ') = preHom k ef eg κ ≫ preHom k eg ej κ' := by
  subst ef eg ej
  exact Functor.map_comp _ _ _

theorem preHom_id : preHom k ef ef (𝟙 (famObj f)) = 𝟙 _ := by
  subst ef
  exact CategoryTheory.Functor.map_id _ _

instance (κ : famObj f ⟶ famObj g) [IsIso κ] : IsIso (preHom k ef eg κ) := by
  subst ef eg
  exact Functor.map_isIso _ _

theorem preHom_inv (κ : famObj f ⟶ famObj g) [IsIso κ] :
    preHom k eg ef (inv κ) = inv (preHom k ef eg κ) := by
  subst ef eg
  exact Functor.map_inv _ _

end Pre

section Whisker

variable (D)

/-- A transformation with a further parameter. -/
def whiskerTrans (h : K ⊗ Δ[1] ⟶ X) : (K ⊗ D) ⊗ Δ[1] ⟶ X ⊗ D :=
  lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ h) (fst _ _ ≫ snd _ _)

/-- The class of a transformation with a further parameter. -/
def whiskerHom (κ : famObj f ⟶ famObj g) : famObj (f ▷ D) ⟶ famObj (g ▷ D) :=
  (Truncated.mapHomotopyCategory ((truncation 2).map (whiskerMap K X D))).map κ

theorem whiskerHom_cls {h : K ⊗ Δ[1] ⟶ X} (h₀ : ι₀ ≫ h = f) (h₁ : ι₁ ≫ h = g) :
    whiskerHom D (cls h h₀ h₁) =
      cls (whiskerTrans D h) (by subst h₀; rfl) (by subst h₁; rfl) := rfl

theorem whiskerHom_comp (κ : famObj f ⟶ famObj g) (κ' : famObj g ⟶ famObj j) :
    whiskerHom D (κ ≫ κ') = whiskerHom D κ ≫ whiskerHom D κ' :=
  Functor.map_comp _ _ _

instance (κ : famObj f ⟶ famObj g) [IsIso κ] : IsIso (whiskerHom D κ) := Functor.map_isIso _ _

end Whisker

section Classes

variable {h : K ⊗ Δ[1] ⟶ X} (h₀ : ι₀ ≫ h = f) (h₁ : ι₁ ≫ h = g)

/-- A transformation whose class is an isomorphism has invertible components. -/
theorem isInvertibleTransformation_of_isIso_cls [Quasicategory X] [IsIso (cls h h₀ h₁)] :
    IsInvertibleTransformation h := by
  obtain ⟨h', h₀', h₁', e⟩ := exists_cls_eq (inv (cls h h₀ h₁))
  rw [isInvertibleTransformation_iff h h₀ h₁]
  have key : ∀ {f g : K ⟶ X} {a b : K ⊗ Δ[1] ⟶ X} (a₀ : ι₀ ≫ a = f) (a₁ : ι₁ ≫ a = g)
      (b₀ : ι₀ ≫ b = g) (b₁ : ι₁ ≫ b = f) (_ : cls a a₀ a₁ ≫ cls b b₀ b₁ = 𝟙 _) (k : K _⦋0⦌),
      Truncated.HomotopyCategory.homMk (component a a₀ a₁ k).toTruncated ≫
        Truncated.HomotopyCategory.homMk (component b b₀ b₁ k).toTruncated = 𝟙 _ := by
    intro f g a b a₀ a₁ b₀ b₁ hab k
    obtain ⟨σ, h₂, h₀, h₁⟩ := (cls_comp_cls_iff a b (fst K Δ[1] ≫ f) a₀ a₁ b₀ b₁
      (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)).1 (hab.trans (cls_fst f _ _).symm)
    obtain ⟨s⟩ := nonempty_compStruct_component (a₀ := a₀) (a₁ := a₁) (b₀ := b₀) (b₁ := b₁)
      (c₀ := ι₀_fst_assoc _ _) (c₁ := ι₁_fst_assoc _ _) h₂ h₀ h₁ k
    have e := Truncated.HomotopyCategory.homMk_comp_homMk s.toTruncated
    rw [component_fst] at e
    exact e.trans (Truncated.HomotopyCategory.homMk_id _)
  exact fun k => ⟨_, key _ _ h₀' h₁' (by rw [e, IsIso.hom_inv_id]) k,
    key _ _ _ _ (by rw [e, IsIso.inv_hom_id]) k⟩

end Classes

section Transports

variable {O : Type u} [Category.{0} O] {A : SSet.{u}} {q : A ⟶ nerve O} {s v : (nerve O) _⦋0⦌}

/-- A transformation in a fibre lies over a constant edge. -/
theorem comp_fibre_ι_comp (κ : K ⊗ Δ[1] ⟶ (fibre q v : SSet.{u})) :
    (κ ≫ (fibre q v).ι) ≫ q = snd K Δ[1] ≫ SSet.yonedaEquiv.symm ((nerve O).σ 0 v) := by
  rw [Category.assoc, fibre_ι_comp, show SSet.yonedaEquiv.symm ((nerve O).σ 0 v) =
    (SSet.const v : Δ[1] ⟶ nerve O) from (Equiv.symm_apply_eq _).2 (congrArg
      (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => (nerve O).map φ.op v) (Subsingleton.elim _ _)), comp_const, comp_const]

/-- **Transports can be cancelled**: two transformations in a fibre that have the same composite
with a transport have the same class. -/
theorem cls_eq_of_comp_cls_eq [Quasicategory A] (hq : InnerFibration q) {e : Edge s v}
    {h : K ⊗ Δ[1] ⟶ A} (hh : IsCoCartesianTransformation q e.edge h) {a : K ⟶ A}
    {b b' : K ⟶ (fibre q v : SSet.{u})} (h₀ : ι₀ ≫ h = a) (h₁ : ι₁ ≫ h = b ≫ (fibre q v).ι)
    {κ κ' : famObj b ⟶ famObj b'}
    (hκ : cls h h₀ h₁ ≫ postHom (fibre q v).ι rfl rfl κ =
      cls h h₀ h₁ ≫ postHom (fibre q v).ι rfl rfl κ') : κ = κ' := by
  have : Quasicategory (fibre q v : SSet.{u}) := quasicategory_fibre _ _
  obtain ⟨k, k₀, k₁, rfl⟩ := exists_cls_eq κ
  obtain ⟨k', k₀', k₁', rfl⟩ := exists_cls_eq κ'
  have e₀ : ι₀ ≫ k ≫ (fibre q v).ι = b ≫ (fibre q v).ι := by rw [← Category.assoc, k₀]
  have e₁ : ι₁ ≫ k ≫ (fibre q v).ι = b' ≫ (fibre q v).ι := by rw [← Category.assoc, k₁]
  have e₀' : ι₀ ≫ k' ≫ (fibre q v).ι = b ≫ (fibre q v).ι := by rw [← Category.assoc, k₀']
  have e₁' : ι₁ ≫ k' ≫ (fibre q v).ι = b' ≫ (fibre q v).ι := by rw [← Category.assoc, k₁']
  obtain ⟨c, c₀, c₁, hc⟩ := exists_cls_eq (cls h h₀ h₁ ≫ cls (k ≫ (fibre q v).ι) e₀ e₁)
  obtain ⟨ρ, h₂, hρ₀, hρ₁⟩ := (cls_comp_cls_iff _ _ c h₀ h₁ e₀ e₁ c₀ c₁).1 hc.symm
  obtain ⟨ρ', h₂', hρ₀', hρ₁'⟩ := (cls_comp_cls_iff _ _ c h₀ h₁ e₀' e₁' c₀ c₁).1
    (hκ.symm.trans hc.symm)
  have base : ∀ (κ : K ⊗ Δ[1] ⟶ (fibre q v : SSet.{u})) (ρ : K ⊗ Δ[2] ⟶ A)
      (_ : K ◁ stdSimplex.δ 2 ≫ ρ = h) (_ : K ◁ stdSimplex.δ 0 ≫ ρ = κ ≫ (fibre q v).ι),
      ρ ≫ q = snd _ _ ≫ SSet.yonedaEquiv.symm ((nerve O).σ 1 e.edge) := by
    intro κ ρ h₂ h₀
    refine Monadicity.nerve_prism_hom_ext ?_ ?_
    · rw [← Category.assoc, h₂, hh.1, prism_face]
      exact congrArg (fun y => snd _ Δ[1] ≫ SSet.yonedaEquiv.symm y)
        (δ_comp_σ_succ_apply (S := nerve O) (1 : Fin 2) e.edge).symm
    · rw [← Category.assoc, h₀, comp_fibre_ι_comp, prism_face]
      exact congrArg (fun y => snd _ Δ[1] ≫ SSet.yonedaEquiv.symm y)
        ((δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) (by simp) e.edge).trans
          (congrArg _ e.tgt_eq)).symm
  obtain ⟨t, t₂, t₁, t₀⟩ := exists_homotopy_of_prisms hq hh.2 (base k ρ h₂ hρ₀) h₂ hρ₀ hρ₁
    (base k' ρ' h₂' hρ₀') h₂' hρ₀' hρ₁'
  have t₀' : K ◁ stdSimplex.δ 0 ≫ t = fst K Δ[1] ≫ b' := by
    rw [← cancel_mono (fibre q v).ι, t₀, c₁, Category.assoc]
  have key := (cls_comp_cls_iff k (fst K Δ[1] ≫ b') k' k₀ k₁ (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)
    k₀' k₁').2 ⟨t, t₂, t₀', t₁⟩
  rw [cls_fst, Category.comp_id] at key
  exact key

/-- Families over an edge factor through transports along it. -/
theorem exists_cls_comp_eq [Quasicategory A] (hq : IsCoCartesianFibration q) {e : Edge s v}
    {h h' : K ⊗ Δ[1] ⟶ A} (hh : IsCoCartesianTransformation q e.edge h) {a : K ⟶ A}
    {b b' : K ⟶ (fibre q v : SSet.{u})} (h₀ : ι₀ ≫ h = a) (h₁ : ι₁ ≫ h = b ≫ (fibre q v).ι)
    (hp' : h' ≫ q = snd K Δ[1] ≫ SSet.yonedaEquiv.symm e.edge) (h₀' : ι₀ ≫ h' = a)
    (h₁' : ι₁ ≫ h' = b' ≫ (fibre q v).ι) :
    ∃ κ : famObj b ⟶ famObj b', cls h h₀ h₁ ≫ postHom (fibre q v).ι rfl rfl κ = cls h' h₀' h₁' := by
  have := hq.1
  have d₂ : (nerve O).δ 2 ((nerve O).σ 1 e.edge) = e.edge :=
    δ_comp_σ_succ_apply (S := nerve O) (1 : Fin 2) e.edge
  have d₁ : (nerve O).δ 1 ((nerve O).σ 1 e.edge) = e.edge :=
    δ_comp_σ_self_apply (S := nerve O) (1 : Fin 2) e.edge
  have d₀ : (nerve O).δ 0 ((nerve O).σ 1 e.edge) = (nerve O).σ 0 v :=
    (δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) (by simp) e.edge).trans
      (congrArg _ e.tgt_eq)
  obtain ⟨ρ, h₂, hρ₁, hρ⟩ := exists_prism_of_coCartesian hq.1 h h' (h₀.trans h₀'.symm) hh.2
    (snd _ _ ≫ SSet.yonedaEquiv.symm ((nerve O).σ 1 e.edge)) (by rw [prism_face, d₂, hh.1])
    (by rw [prism_face, d₁, hp'])
  have hw : (K ◁ SSet.stdSimplex.δ 0 ≫ ρ) ≫ q = SSet.const v := by
    rw [prism_side_comp hρ 0, d₀, show SSet.yonedaEquiv.symm ((nerve O).σ 0 v) =
      (SSet.const v : Δ[1] ⟶ nerve O) from (Equiv.symm_apply_eq _).2 (congrArg
        (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => (nerve O).map φ.op v) (Subsingleton.elim _ _)), comp_const]
  let θ : K ⊗ Δ[1] ⟶ (fibre q v : SSet.{u}) := Subcomplex.lift _ (range_le_fibre q v _ hw)
  have hθ : θ ≫ (fibre q v).ι = K ◁ SSet.stdSimplex.δ 0 ≫ ρ := Subcomplex.lift_ι _ _
  obtain ⟨-, hm, ht⟩ := prism_side_corners ρ
  have θ₀ : ι₀ ≫ θ = b := by
    rw [← cancel_mono (fibre q v).ι, Category.assoc, hθ, ← hm, h₂, h₁]
  have θ₁ : ι₁ ≫ θ = b' := by
    rw [← cancel_mono (fibre q v).ι, Category.assoc, hθ, ← ht, hρ₁, h₁']
  have key := (cls_comp_cls_iff h (θ ≫ (fibre q v).ι) h' h₀ h₁ (by rw [← Category.assoc, θ₀])
    (by rw [← Category.assoc, θ₁]) h₀' h₁').2 ⟨ρ, h₂, hθ.symm, hρ₁⟩
  exact ⟨cls θ θ₀ θ₁, key⟩

/-- **Transports along one edge compare** by a unique isomorphism. -/
theorem exists_isIso_comparison [Quasicategory A] (hq : IsCoCartesianFibration q) {e : Edge s v}
    {h h' : K ⊗ Δ[1] ⟶ A} (hh : IsCoCartesianTransformation q e.edge h)
    (hh' : IsCoCartesianTransformation q e.edge h') {a : K ⟶ A}
    {b b' : K ⟶ (fibre q v : SSet.{u})} (h₀ : ι₀ ≫ h = a) (h₁ : ι₁ ≫ h = b ≫ (fibre q v).ι)
    (h₀' : ι₀ ≫ h' = a) (h₁' : ι₁ ≫ h' = b' ≫ (fibre q v).ι) :
    ∃ κ : famObj b ⟶ famObj b', IsIso κ ∧
      cls h h₀ h₁ ≫ postHom (fibre q v).ι rfl rfl κ = cls h' h₀' h₁' := by
  obtain ⟨κ, hκ⟩ := exists_cls_comp_eq hq hh h₀ h₁ hh'.1 h₀' h₁'
  obtain ⟨κ', hκ'⟩ := exists_cls_comp_eq hq hh' h₀' h₁' hh.1 h₀ h₁
  refine ⟨κ, ⟨κ', cls_eq_of_comp_cls_eq hq.1 hh h₀ h₁ ?_,
    cls_eq_of_comp_cls_eq hq.1 hh' h₀' h₁' ?_⟩, hκ⟩
  · rw [postHom_comp _ rfl rfl rfl, ← Category.assoc, hκ, hκ', postHom_id, Category.comp_id]
  · rw [postHom_comp _ rfl rfl rfl, ← Category.assoc, hκ', hκ, postHom_id, Category.comp_id]

end Transports

end SatakeTheory
