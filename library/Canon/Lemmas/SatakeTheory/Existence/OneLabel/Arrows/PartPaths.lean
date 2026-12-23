import Canon.Lemmas.LanglandsTheory.Family.RestrictedValues
import Canon.Lemmas.LanglandsTheory.Sections.ValuesHomotopy
import Canon.Lemmas.LanglandsSpectral.HK.Family.TransportIndependence

/-!
# Values along paths of points

Points over a part of a chain of operators with paths to another part give an arrow from the
pullback of the value of a section at the first part to that of its value at the second.  Two
families of paths from the same points give the same arrow up to an isomorphism of pullbacks that
does not depend on the section.

## Main definitions and results

* `SatakeTheory.PartPath`: points over a part with paths to another one.
* `SatakeTheory.PartPath.valueHom`: the arrow between pullbacks of values.
* `SatakeTheory.PartPath.exists_targetIso`: the comparison of two families of paths.
-/

noncomputable section

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat LanglandsSpectral LanglandsTheory.Sections
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace SatakeTheory

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {n : ℕ} {σ : ComposableArrows O n}
  {B E W K L : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}
  {a : K ⟶ B} {x y : SubOperation π σ}

variable (β a) in
/-- Paths over a map of parts from points over the first part. -/
structure PartPath (f : x ⟶ y) (d : K ⟶ partSpace ω x) where
  /-- The ends of the paths. -/
  target : K ⟶ partSpace ω y
  /-- The paths. -/
  path : K ⊗ (Δ[1] : SSet.{w}) ⟶ W
  path_toOperation : path ≫ ω = snd _ _ ≫ partEdge f ≫ nerveMap (SubOperation.toOperation σ)
  path_base : path ≫ β = fst _ _ ≫ a
  ι₀_path : ι₀ ≫ path = d ≫ pullback.snd _ _
  ι₁_path : ι₁ ≫ path = target ≫ pullback.snd _ _

/-- The value of a section at a vertex of a family of parts is the pullback of its value at the part
there. -/
theorem comp_partsValue {s : partPoints ω σ ⟶ E} (hs : IsCorrespondenceSection ω β p σ s)
    {γ : L ⟶ nerve (SubOperation π σ)} {H : K ⊗ L ⟶ W}
    (hω : H ≫ ω = snd _ _ ≫ γ ≫ nerveMap (SubOperation.toOperation σ)) (hβ : H ≫ β = fst _ _ ≫ a)
    {v : L _⦋0⦌} (hv : γ.app _ v = nerveEquiv.symm x) {d : K ⟶ partSpace ω x}
    (hd : d ≫ partSpace.base ω β x = a) (h : lift (𝟙 K) (SSet.const v) ≫ H = d ≫ pullback.snd _ _) :
    (SSet.const v : (Δ[0] : SSet.{w}) ⟶ L) ≫ partsValue γ H hω a hβ hs =
      partValue x hs ≫ sectionsPullback p d hd := by
  let c : (Δ[0] : SSet.{w}) ⟶ L := SSet.const v
  have hγ : c ≫ γ = partVertex x := (SSet.const_comp _ _).trans (congrArg SSet.const hv)
  have h₁ := partsValue_whiskerLeft γ H hω a hβ hs c
    (by rw [Category.assoc, hω, whiskerLeft_snd_assoc, Category.assoc])
    (by rw [Category.assoc, hβ, whiskerLeft_fst_assoc])
  simp only [hγ] at h₁
  refine h₁.symm.trans (partsValue_comp p (partVertex x) _ (partVertex_toOperation x)
    (Category.assoc _ _ _) hs d hd ((whiskerRight_fst_assoc _ _ _).trans ?_) _ _)
  rw [← h, ← Category.assoc]
  refine congrArg (· ≫ H) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · rw [whiskerLeft_fst, Category.assoc, lift_fst, Category.comp_id]
  · rw [whiskerLeft_snd, Category.assoc, lift_snd]
    exact (SSet.comp_const _ _).trans (SSet.comp_const _ _).symm

namespace PartPath

variable {f : x ⟶ y} {d : K ⟶ partSpace ω x} (G : PartPath β a f d)

include G in
theorem source_base : d ≫ partSpace.base ω β x = a := by
  rw [partSpace.base, operationPoints.base, ← Category.assoc, ← G.ι₀_path, Category.assoc,
    G.path_base, ι₀_fst_assoc]

theorem target_base : G.target ≫ partSpace.base ω β y = a := by
  rw [partSpace.base, operationPoints.base, ← Category.assoc, ← G.ι₁_path, Category.assoc,
    G.path_base, ι₁_fst_assoc]

variable {s : partPoints ω σ ⟶ E} (hs : IsCorrespondenceSection ω β p σ s)

/-- The edge of sections of a family of paths. -/
def valueEdge :
    Edge ((sectionsPullback p d G.source_base).app _ (SSet.yonedaEquiv (partValue x hs)))
      ((sectionsPullback p G.target G.target_base).app _ (SSet.yonedaEquiv (partValue y hs))) :=
  Edge.mk (SSet.yonedaEquiv (partsValue (partEdge f) G.path G.path_toOperation a G.path_base hs))
    ((LanglandsSpectral.δ_one_yonedaEquiv _).trans ((congrArg SSet.yonedaEquiv (comp_partsValue hs _
      _ (by rw [yonedaEquiv_symm_app_zero, (nerve.edgeMk _).src_eq]) G.source_base
        G.ι₀_path)).trans (SSet.yonedaEquiv_comp _ _)))
    ((LanglandsSpectral.δ_zero_yonedaEquiv _).trans ((congrArg SSet.yonedaEquiv (comp_partsValue hs
      _ _ (by rw [yonedaEquiv_symm_app_one, (nerve.edgeMk _).tgt_eq]) G.target_base
        G.ι₁_path)).trans (SSet.yonedaEquiv_comp _ _)))

/-- **The arrow of sections of a family of paths**, between the pullbacks of values. -/
def valueHom : (sectionsFunctor p d G.source_base).obj (valueObj hs x) ⟶
    (sectionsFunctor p G.target G.target_base).obj (valueObj hs y) :=
  HomotopyCategory.homMk (G.valueEdge hs).toTruncated

/-- The arrow of restricted paths is the pullback of the arrow of the paths. -/
theorem map_valueHom {K' : SSet.{w}} {a' : K' ⟶ B} {v : K' ⟶ K} (hv : v ≫ a = a')
    {d' : K' ⟶ partSpace ω x} (G' : PartPath β a' f d') (h : v ▷ Δ[1] ≫ G.path = G'.path) :
    (sectionsFunctor p v hv).map (G.valueHom hs) ≍ G'.valueHom hs := by
  refine (homMk_heq_of_edge_eq (sectionsPullback p v hv) (G.valueEdge hs) (G'.valueEdge hs)
    ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_))).symm
  exact (partsValue_comp p (partEdge f) G.path G.path_toOperation G.path_base hs v hv h
    G'.path_toOperation G'.path_base).symm

variable (d) in
/-- The paths of a transport. -/
def ofTransport (T : PartTransport ω β f) (hd : d ≫ partSpace.base ω β x = a) :
    PartPath β a f d where
  target := d ≫ T.target
  path := d ▷ Δ[1] ≫ T.path
  path_toOperation := by rw [Category.assoc, T.path_toOperation, whiskerRight_snd_assoc]
  path_base := by rw [Category.assoc, T.path_base, whiskerRight_fst_assoc, hd]
  ι₀_path := by rw [ι₀_comp_assoc, T.ι₀_path]
  ι₁_path := by rw [ι₁_comp_assoc, T.ι₁_path, Category.assoc]

/-- The arrow of the paths of a transport is the pullback of its arrow. -/
theorem valueHom_ofTransport (T : PartTransport ω β f) (hd : d ≫ partSpace.base ω β x = a) :
    (ofTransport d T hd).valueHom hs ≍ (sectionsFunctor p d hd).map (T.valueHom hs) := by
  refine homMk_heq_of_edge_eq (sectionsPullback p d hd) (T.valueEdge hs)
    ((ofTransport d T hd).valueEdge hs) ((SSet.yonedaEquiv_comp _ _).symm.trans
      (congrArg SSet.yonedaEquiv ?_))
  exact (partsValue_comp p (partEdge f) T.path T.path_toOperation T.path_base hs d hd rfl _ _).symm

/-- **Two families of paths from the same points are homotopic.** -/
theorem exists_homotopy (hW : leftFibrations (lift ω β)) (G' : PartPath β a f d) :
    ∃ M : PartPath β (fst K Δ[1] ≫ a) f (fst _ _ ≫ d),
      ι₀ ▷ Δ[1] ≫ M.path = G.path ∧ ι₁ ▷ Δ[1] ≫ M.path = G'.path := by
  let τ : (Δ[1] : SSet.{w}) ⟶ nerve (Operation π) :=
    partEdge f ≫ nerveMap (SubOperation.toOperation σ)
  have hg (G : PartPath β a f d) : G.path ≫ lift ω β = lift (snd _ _ ≫ τ) (fst _ _ ≫ a) :=
    CartesianMonoidalCategory.hom_ext _ _
      (by rw [Category.assoc, lift_fst, lift_fst, G.path_toOperation])
      (by rw [Category.assoc, lift_snd, lift_snd, G.path_base])
  have : Mono (ι₀ : K ⟶ K ⊗ Δ[1]) := mono_of_mono_fac (ι₀_fst K)
  obtain ⟨M, M₀, M₁, hM, hM'⟩ := hW.exists_homotopy_of_leftAnodyne ι₀ (leftAnodyne_ι₀ K) G.path
    G'.path (G.ι₀_path.trans G'.ι₀_path.symm) ((hg G).trans (hg G').symm)
  rw [hg G] at hM
  rw [G.ι₀_path] at hM'
  let S : (K ⊗ (Δ[1] : SSet.{w})) ⊗ (Δ[1] : SSet.{w}) ⟶ (K ⊗ (Δ[1] : SSet.{w})) ⊗ Δ[1] :=
    lift (lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst _ _ ≫ snd _ _)
  have hN : (S ≫ M) ≫ ω = snd _ _ ≫ τ := by
    simpa [S] using congrArg (S ≫ · ≫ fst _ _) hM
  have hN' : (S ≫ M) ≫ β = fst _ _ ≫ fst _ _ ≫ a := by
    simpa [S] using congrArg (S ≫ · ≫ snd _ _) hM
  have hS (v : K ⟶ K ⊗ Δ[1]) (i : Fin 2) (hv : v = lift (𝟙 K) (SSet.const
      (stdSimplex.obj₀Equiv.symm i))) : v ▷ (Δ[1] : SSet.{w}) ≫ S =
        lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) := by
    subst hv
    refine CartesianMonoidalCategory.hom_ext _ _
      (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) ?_ <;> simp [S]
  refine ⟨⟨pullback.lift (SSet.stdSimplex.isTerminalObj₀.from _) (ι₁ ≫ S ≫ M) ?_, S ≫ M, hN, hN',
    ?_, (pullback.lift_snd _ _ _).symm⟩, ?_, ?_⟩
  · rw [Category.assoc, hN, ι₁_snd_assoc, ← Category.assoc, SSet.const_comp,
      yonedaEquiv_symm_app_one, (nerve.edgeMk _).tgt_eq, const_nerveMap_toOperation]
    exact SSet.comp_const _ _
  · rw [Category.assoc]
    refine Eq.trans ?_ hM'
    rw [← Category.assoc]
    refine congrArg (· ≫ M) (CartesianMonoidalCategory.hom_ext _ _
      (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) ?_) <;> simp [S]
  · rw [← M₀]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ M) (hS ι₀ 0 rfl))
  · rw [← M₁]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ M) (hS ι₁ 1 rfl))

/-- The ends of restricted paths. -/
theorem comp_target_eq {K' : SSet.{w}} {a' : K' ⟶ B} {v : K' ⟶ K} {d' : K' ⟶ partSpace ω x}
    (G' : PartPath β a' f d') (h : v ▷ Δ[1] ≫ G.path = G'.path) : v ≫ G.target = G'.target := by
  refine pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  rw [← G'.ι₁_path, ← h, ι₁_comp_assoc, G.ι₁_path, Category.assoc]

end PartPath

section Ends

variable {A C D P : Type*} [Category* A] [Category* C] [Category* D] [Category* P] {I : C ⥤ P}
  {T : A ⥤ D} {R₀ R₁ : D ⥤ C} {S₀ S₁ : A ⥤ C}

/-- An isomorphism of functors that is an identification on an object carries the images of an arrow
from it to each other, also for functors equal to composites. -/
theorem exists_iso_of_ends (η : R₀ ≅ R₁) (hη : ∀ Z, ∃ e, I.map (η.hom.app Z) = eqToHom e)
    (h₀ : S₀ = T ⋙ R₀) (h₁ : T ⋙ R₁ = S₁) : ∃ θ : S₀ ≅ S₁,
      (∀ Z, ∃ e, I.map (θ.hom.app Z) = eqToHom e) ∧
      ∀ {X : D} {Y : A} {x : C} (m : X ⟶ T.obj Y) (g : x ⟶ S₀.obj Y) (g' : x ⟶ S₁.obj Y),
        (∃ e, η.hom.app X = eqToHom e) → g ≍ R₀.map m → g' ≍ R₁.map m →
          x = R₀.obj X → g ≫ θ.hom.app Y = g' := by
  subst h₀ h₁
  refine ⟨Functor.isoWhiskerLeft T η, fun Z => hη _, fun {X Y x} m g g' ⟨e, he⟩ hg hg' hx => ?_⟩
  subst hx
  obtain rfl := eq_of_heq hg
  refine (η.hom.naturality m).trans ?_
  rw [he]
  exact eq_of_heq ((eqToHom_comp_heq _ _).trans hg'.symm)

end Ends

variable {f : x ⟶ y} {d : K ⟶ partSpace ω x}

/-- Pullbacks along equal maps. -/
theorem sectionsFunctor_comp_eq {K' K'' : SSet.{w}} {a' : K' ⟶ B} {a'' : K'' ⟶ B} {f : K' ⟶ K}
    (hf : f ≫ a = a') {g : K'' ⟶ K'} (hg : g ≫ a' = a'') {h : K'' ⟶ K} (hh : h ≫ a = a'')
    (e : g ≫ f = h) :
    sectionsFunctor p f hf ⋙ sectionsFunctor p g hg = sectionsFunctor p h hh := by
  subst e
  exact sectionsFunctor_comp p f hf g hg

namespace PartPath

/-- **Two families of paths from the same points give the same arrow** up to an isomorphism of
pullbacks. -/
theorem exists_targetIso [Quasicategory (B ⊗ NFin.{w})] (hp : IsCoCartesianFibration p)
    (hW : leftFibrations (lift ω β)) (G G' : PartPath β a f d) :
    ∃ θ : sectionsFunctor p G.target G.target_base ≅ sectionsFunctor p G'.target G'.target_base,
      (∀ Z, ∃ e, (sectionsIndex p a).map (θ.hom.app Z) = eqToHom e) ∧
      ∀ {s : partPoints ω σ ⟶ E} (hs : IsCorrespondenceSection ω β p σ s),
        G.valueHom hs ≫ θ.hom.app (valueObj hs y) = G'.valueHom hs := by
  obtain ⟨M, M₀, M₁⟩ := G.exists_homotopy hW G'
  obtain ⟨η, hη, hη'⟩ := exists_cylinderIso p a hp
  obtain ⟨θ, hθ, h⟩ := exists_iso_of_ends η hη' (sectionsFunctor_comp_eq M.target_base
    (ι₀_fst_assoc (X := K) a) G.target_base (M.comp_target_eq G M₀)).symm
      (sectionsFunctor_comp_eq M.target_base (ι₁_fst_assoc (X := K) a) G'.target_base
        (M.comp_target_eq G' M₁))
  have e (v : K ⟶ K ⊗ Δ[1]) (hv : v ≫ fst K Δ[1] = 𝟙 K) :
      sectionsFunctor p (fst K Δ[1] ≫ d) M.source_base ⋙
        sectionsFunctor p v (by rw [reassoc_of% hv]) = sectionsFunctor p d G.source_base :=
    sectionsFunctor_comp_eq _ _ _ (by rw [reassoc_of% hv])
  refine ⟨θ, hθ, fun hs => h (M.valueHom hs) _ _ ?_ (M.map_valueHom hs _ G M₀).symm
    (M.map_valueHom hs _ G' M₁).symm (Functor.congr_obj (e ι₀ (ι₀_fst K)) _).symm⟩
  exact (congrArg (fun Z => ∃ e, η.hom.app Z = eqToHom e) (Functor.congr_obj
    (sectionsFunctor_comp_eq G.source_base (g := fst K Δ[1]) rfl M.source_base rfl) _)).mp (hη _)

end PartPath

section Diagram

variable {C : Type w} [Category.{0} C] {Γ : C ⥤ SubOperation π σ} {H : K ⊗ nerve C ⟶ W}
  (hω : H ≫ ω = snd _ _ ≫ nerveMap Γ ≫ nerveMap (SubOperation.toOperation σ))
  (hβ : H ≫ β = fst _ _ ≫ a) {s : partPoints ω σ ⟶ E} (hs : IsCorrespondenceSection ω β p σ s)

/-- The image of a constant map to a nerve. -/
theorem const_comp_nerveMap {D : Type w} [Category.{0} D] (F : C ⥤ D) (c : C) :
    (SSet.const (nerveEquiv.symm c) : L ⟶ nerve C) ≫ nerveMap F =
      SSet.const (nerveEquiv.symm (F.obj c)) :=
  (SSet.const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl))

/-- The points of a diagram at one part. -/
def pointsAt (c : C) : K ⟶ partSpace ω (Γ.obj c) :=
  pullback.lift (SSet.stdSimplex.isTerminalObj₀.from _)
    (lift (𝟙 K) (SSet.const (nerveEquiv.symm c)) ≫ H) (by
      rw [Category.assoc, hω, lift_snd_assoc, ← Category.assoc, const_comp_nerveMap,
        const_comp_nerveMap]
      exact SSet.comp_const _ _)

theorem pointsAt_snd (c : C) : pointsAt hω c ≫ pullback.snd _ _ =
    lift (𝟙 K) (SSet.const (nerveEquiv.symm c)) ≫ H :=
  pullback.lift_snd _ _ _

/-- An arrow of a diagram of parts as an edge of parts. -/
theorem edgeMk_comp_nerveMap {D : Type w} [Category.{0} D] (F : C ⥤ D) {c c' : C} (f : c ⟶ c') :
    SSet.yonedaEquiv.symm (nerve.edgeMk f).edge ≫ nerveMap F =
      SSet.yonedaEquiv.symm (nerve.edgeMk (F.map f)).edge := by
  refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans ?_)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The paths of a diagram along one of its arrows. -/
def PartPath.ofDiagram {c c' : C} (f : c ⟶ c') : PartPath β a (Γ.map f) (pointsAt hω c) where
  target := pointsAt hω c'
  path := K ◁ SSet.yonedaEquiv.symm (nerve.edgeMk f).edge ≫ H
  path_toOperation := by
    rw [Category.assoc, hω, whiskerLeft_snd_assoc, ← Category.assoc (SSet.yonedaEquiv.symm _),
      edgeMk_comp_nerveMap]
  path_base := by rw [Category.assoc, hβ, whiskerLeft_fst_assoc]
  ι₀_path := by
    rw [pointsAt_snd, ← Category.assoc, ι₀, lift_whiskerLeft, SSet.const_comp,
      yonedaEquiv_symm_app_zero, (nerve.edgeMk f).src_eq]
  ι₁_path := by
    rw [pointsAt_snd, ← Category.assoc, ι₁, lift_whiskerLeft, SSet.const_comp,
      yonedaEquiv_symm_app_one, (nerve.edgeMk f).tgt_eq]

/-- A value along a diagram is the pullback of the value of the section there. -/
theorem partsValue_app (c : C) (h : pointsAt hω c ≫ partSpace.base ω β (Γ.obj c) = a) :
    (partsValue (nerveMap Γ) H hω a hβ hs).app (op ⦋0⦌) (nerveEquiv.symm c) =
      (sectionsPullback p (pointsAt hω c) h).app _ (SSet.yonedaEquiv (partValue (Γ.obj c) hs)) :=
  (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv (comp_partsValue hs hω hβ
    (v := nerveEquiv.symm c) (ComposableArrows.ext₀ rfl) h (pointsAt_snd hω c).symm)).trans
      (SSet.yonedaEquiv_comp _ _))

/-- The same in the homotopy category. -/
theorem obj_valuesAlong (c : C) (h : pointsAt hω c ≫ partSpace.base ω β (Γ.obj c) = a) :
    (valuesAlong hs Γ H hω hβ).obj c =
      (sectionsFunctor p (pointsAt hω c) h).obj (valueObj hs (Γ.obj c)) :=
  congrArg HomotopyCategory.mk (partsValue_app hω hβ hs c h)

/-- **The value along a diagram on an arrow** is the arrow of its paths. -/
theorem map_valuesAlong {c c' : C} (f : c ⟶ c') :
    (valuesAlong hs Γ H hω hβ).map f ≍ (PartPath.ofDiagram hω hβ f).valueHom hs := by
  let G : PartPath β a (Γ.map f) (pointsAt hω c) := PartPath.ofDiagram hω hβ f
  refine LanglandsTheory.homMk_heq (partsValue_app hω hβ hs c G.source_base)
    (partsValue_app hω hβ hs c' G.target_base)
    ((nerve.edgeMk f).map (partsValue (nerveMap Γ) H hω a hβ hs)) (G.valueEdge hs) ?_
  have h := partsValue_whiskerLeft (nerveMap Γ) H hω a hβ hs
    (SSet.yonedaEquiv.symm (nerve.edgeMk f).edge)
    (by rw [Category.assoc, hω, whiskerLeft_snd_assoc, Category.assoc])
    (by rw [Category.assoc, hβ, whiskerLeft_fst_assoc])
  simp only [edgeMk_comp_nerveMap] at h
  refine Eq.trans ?_ (congrArg SSet.yonedaEquiv h).symm
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rfl

end Diagram

end SatakeTheory

end
