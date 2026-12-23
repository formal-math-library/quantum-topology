/-
Systems of functors on small open subsets extend to the skein category of the surface, for the
locality of skein categories in Cooke, Excision of skein categories and factorisation homology.
-/
import Canon.Lemmas.FurtherNotions.SurfaceDeformation.Invariance
import Canon.Lemmas.RibbonGraph.Surface.FigureEq
import Canon.Lemmas.RibbonGraph.Surface.Locality.Chain
import Canon.Lemmas.RibbonGraph.Surface.Verticals

/-!
# Locality of the skein category

Suppose that, up to isomorphism, the diagrams over `U` have slicings into chains of diagrams over
the members of a basis, that slicings of isomorphic diagrams have equal values, that the slicings
of two diagrams give one of each of their stacks, and that the cube relation over `U` comes from
cube relations over members. Then every system on the basis is the restriction of a linear
functor on the skein category of `U`. Transformations between such functors are determined by
their restrictions, and compatible ones on the members come from one on `U`.

## Main statements

* `RibbonGraphB.SkeinSystem.exists_extension`
* `RibbonGraphB.SkeinSystem.restrictMap_bijective`
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe w v u v' u'

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] {k : Type w} [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] {U : Opens M}
  {E : Type u'} [Category.{v'} E] [Preadditive E] [Linear k E]

/-- A family of morphisms between the values of two linear functors on the skein category is
natural as soon as it commutes with the morphisms of diagrams. -/
theorem SkeinCat.naturality_of_homMk {F G : SkeinCat k θ U ⥤ E} [F.Additive] [G.Additive]
    (hF : ∀ {P Q : SkeinCat k θ U} (r : k) (f : P ⟶ Q), F.map (r • f) = r • F.map f)
    (hG : ∀ {P Q : SkeinCat k θ U} (r : k) (f : P ⟶ Q), G.map (r • f) = r • G.map f)
    (α : ∀ P, F.obj P ⟶ G.obj P)
    (h : ∀ {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (T : SurfaceDiagram U X Y),
      F.map (SkeinCat.homMk k θ T) ≫ α (SkeinCat.obj k θ Y) =
        α (SkeinCat.obj k θ X) ≫ G.map (SkeinCat.homMk k θ T))
    {P Q : SkeinCat k θ U} (f : P ⟶ Q) : F.map f ≫ α Q = α P ≫ G.map f := by
  induction f using SkeinCat.hom_induction with
  | id P => simp
  | comp_homMk g T ih =>
    rw [Functor.map_comp, Functor.map_comp, Category.assoc, h T, ← Category.assoc, ih,
      Category.assoc]
  | zero P Q => simp
  | add f g hf hg => simp [hf, hg]
  | smul r f hf => simp [hF, hG, hf]

variable {P : Opens M → Prop}

/-- **Extension of a system.** A system on a basis is the restriction of a linear functor on the
skein category of the surface, given slicings of diagrams with coherent values. -/
theorem SkeinSystem.exists_extension [T2Space M] (hθ : TensorCat.IsRibbon θ)
    (Ψ : SkeinSystem k θ E P) (hP : IsFineBasisOn U P)
    (IsSliced : ∀ {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C},
      SurfaceDiagram U X Y → SurfaceChain P X Y → Prop)
    (exists_sliced : ∀ {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (T : SurfaceDiagram U X Y),
      ∃ (T' : SurfaceDiagram U X Y) (L : SurfaceChain P X Y), T.SpaceIsotopic T' ∧ IsSliced T' L)
    (value_eq : ∀ {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {T T' : SurfaceDiagram U X Y}
      {L L' : SurfaceChain P X Y}, IsSliced T L → IsSliced T' L' → T.SpaceIsotopic T' →
        Ψ.chainValue hP L = Ψ.chainValue hP L')
    (single : ∀ {W : Opens M} (hW : P W) {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) W C}
      (T : SurfaceDiagram W X Y), IsSliced (T.inclusion (hP.le W hW))
        (SurfaceChain.cons (X := X.inclusion (hP.le W hW)) (Y := Y.inclusion (hP.le W hW)) W hW
          X.mem_surface Y.mem_surface T (.nil _)))
    (stack : ∀ {X Y Z : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {F F' : SurfaceDiagram U X Y}
      {G G' : SurfaceDiagram U Y Z} {H : SurfaceDiagram U X Z} {L : SurfaceChain P X Y}
      {L' : SurfaceChain P Y Z}, F.IsStack G H → F.SpaceIsotopic F' → IsSliced F' L →
        G.SpaceIsotopic G' → IsSliced G' L' →
        ∃ (H' : SurfaceDiagram U X Z) (L'' : SurfaceChain P X Z), H.SpaceIsotopic H' ∧
          IsSliced H' L'' ∧
            Ψ.chainValue hP L'' = Ψ.chainValue hP L ≫ Ψ.chainValue hP L')
    (cube : ∀ {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {n : ℕ} (a : Fin n → k)
      (T : Fin n → SurfaceDiagram U X Y), SurfaceDiagram.IsCubeRelation k θ a T →
        ∃ (W : Opens M) (hW : P W) (hX : ∀ a ∈ X.pts, a.1.proj ∈ W)
          (Z : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) W C)
          (T' : Fin n → SurfaceDiagram W (X.restrict W hX) Z)
          (R : SurfaceDiagram U (Z.inclusion (hP.le W hW)) Y),
          SurfaceDiagram.IsCubeRelation k θ a T' ∧ ∀ i, ∃ H : SurfaceDiagram U X Y,
            ((T' i).inclusion (hP.le W hW)).IsStack R H ∧ (T i).SpaceIsotopic H) :
    ∃ (Φ : SkeinCat k θ U ⥤ E) (_ : Φ.Additive) (_ : Φ.Linear k),
      Nonempty (SkeinSystem.restrict Φ hP.le ≅ Ψ) := by
  let c : ∀ {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}, SurfaceDiagram U X Y →
      (Ψ.base hP X ⟶ Ψ.base hP Y) := fun T =>
    Ψ.chainValue hP (exists_sliced T).choose_spec.choose
  have hc : ∀ {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {T T' : SurfaceDiagram U X Y}
      {L : SurfaceChain P X Y}, T.SpaceIsotopic T' → IsSliced T' L →
      c T = Ψ.chainValue hP L := fun {_ _ T _ _} h hL =>
    value_eq (exists_sliced T).choose_spec.choose_spec.2 hL
      (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _
        (exists_sliced T).choose_spec.choose_spec.1) h)
  have hsingle : ∀ {W : Opens M} (hW : P W) {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) W C}
      (T : SurfaceDiagram W X Y), c (T.inclusion (hP.le W hW)) =
        (Ψ.baseIso hP (X.inclusion (hP.le W hW)) hW X.mem_surface).hom ≫ (Ψ.app W hW).map (SkeinCat.homMk k θ T) ≫
          (Ψ.baseIso hP (Y.inclusion (hP.le W hW)) hW Y.mem_surface).inv := fun {W} hW {X Y} T =>
    (hc (Relation.EqvGen.refl _) (single hW T)).trans
      (Ψ.chainValue_single hP (X := X.inclusion (hP.le W hW)) (Y := Y.inclusion (hP.le W hW)) hW
        X.mem_surface Y.mem_surface T)
  have h_space : ∀ {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {T T' : SurfaceDiagram U X Y},
      T.SpaceIsotopic T' → c T = c T' := fun {_ _ _ T'} h =>
    hc (Relation.EqvGen.trans _ _ _ h (exists_sliced T').choose_spec.choose_spec.1)
      (exists_sliced T').choose_spec.choose_spec.2
  have h_stack : ∀ {X B Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {F : SurfaceDiagram U X B}
      {G : SurfaceDiagram U B Y} {H : SurfaceDiagram U X Y}, F.IsStack G H →
      c F ≫ c G = c H := by
    intro X B Y F G H h
    obtain ⟨H', L'', h₁, h₂, h₃⟩ := stack h (exists_sliced F).choose_spec.choose_spec.1
      (exists_sliced F).choose_spec.choose_spec.2 (exists_sliced G).choose_spec.choose_spec.1
      (exists_sliced G).choose_spec.choose_spec.2
    exact ((hc h₁ h₂).trans h₃).symm
  have h_vert : ∀ {X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {T : SurfaceDiagram U X X},
      T.IsVertical → c T = 𝟙 (Ψ.base hP X) := by
    intro X T hT
    have key : ∀ {W : Opens M} (hW : P W) {X' : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) W C}
        (V : SurfaceDiagram W X' X'), V.IsVertical →
        c (V.inclusion (hP.le W hW)) = 𝟙 (Ψ.base hP (X'.inclusion (hP.le W hW))) := by
      intro W hW X' V hV
      exact (hsingle hW V).trans ((congrArg (CategoryStruct.comp _)
        ((congrArg (fun f => CategoryStruct.comp f _)
          ((congrArg (Ψ.app W hW).map (SkeinCat.homMk_eq_id k θ hV)).trans
            ((Ψ.app W hW).map_id _))).trans (Category.id_comp _))).trans (Iso.hom_inv_id _))
    obtain ⟨W, hW, -, hX⟩ := hP.exists_mem_boundary X le_rfl X.mem_surface
    by_cases hU : ∃ p, p ∈ U
    · obtain ⟨p, hp⟩ := hU
      have e : ((SurfaceDiagram.verticals (X.restrict W hX)).inclusion (hP.le W hW)).figure =
          T.figure :=
        (SurfaceDiagram.isVertical_verticals (X.restrict W hX)).trans hT.symm
      exact (h_space (Relation.EqvGen.rel _ _
        (SurfaceDiagram.isotopicB_of_figure_eq e hp))).trans
        (key hW _ (SurfaceDiagram.isVertical_verticals (X.restrict W hX)))
    · obtain rfl : W = U :=
        le_antisymm (hP.le W hW) fun p hp => (hU ⟨p, hp⟩).elim
      exact key hW T hT
  have hzero : ∀ {W : Opens M} (hW : P W) {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) W C} {n : ℕ}
      (a : Fin n → k) (T : Fin n → SurfaceDiagram W X Y), SurfaceDiagram.IsCubeRelation k θ a T →
      ∑ i, a i • c ((T i).inclusion (hP.le W hW)) = 0 := by
    intro W hW X Y n a T hT
    have := Ψ.additive W hW
    have e : ∑ i, (Ψ.baseIso hP (X.inclusion (hP.le W hW)) hW X.mem_surface).hom ≫
        (Ψ.app W hW).map (a i • SkeinCat.homMk k θ (T i)) ≫
          (Ψ.baseIso hP (Y.inclusion (hP.le W hW)) hW Y.mem_surface).inv = 0 := by
      rw [← Preadditive.comp_sum]
      refine (congrArg (CategoryStruct.comp _)
        ((Preadditive.sum_comp _ _ _).symm.trans ?_)).trans Limits.comp_zero
      exact (congrArg (fun f => CategoryStruct.comp f _)
        ((Functor.map_sum _ _ _).symm.trans
          ((congrArg (Ψ.app W hW).map (SkeinCat.sum_smul_homMk_eq_zero k θ a T hT)).trans
            (Functor.map_zero _ _ _)))).trans Limits.zero_comp
    refine (Finset.sum_congr rfl fun i _ => ?_).trans e
    rw [hsingle hW (T i)]
    exact ((congrArg (CategoryStruct.comp _) ((congrArg (fun f => CategoryStruct.comp f _)
      (Ψ.map_smul hW (a i) _)).trans (Linear.smul_comp _ _ _ _ _ _))).trans
        (Linear.comp_smul _ _ _ _ _ _)).symm
  have h_cube : ∀ {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {n : ℕ} (a : Fin n → k)
      (T : Fin n → SurfaceDiagram U X Y), SurfaceDiagram.IsCubeRelation k θ a T →
      ∑ i, a i • c (T i) = 0 := by
    intro X Y n a T h
    obtain ⟨W, hW, hX, Z, T', R, hT', e⟩ := cube a T h
    have key : ∀ i, a i • c (T i) = (a i • c ((T' i).inclusion (hP.le W hW))) ≫ c R := fun i => by
      obtain ⟨H, hH, hTH⟩ := e i
      exact (congrArg (a i • ·) ((h_space hTH).trans (h_stack hH).symm)).trans
        (Linear.smul_comp _ _ _ _ _ _).symm
    exact (Finset.sum_congr rfl fun i _ => key i).trans ((Preadditive.sum_comp _ _ _).symm.trans
      ((congrArg (fun f => CategoryStruct.comp f (c R)) (hzero hW a T' hT')).trans
        Limits.zero_comp))
  have h_iso : ∀ {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {T T' : SurfaceDiagram U X Y},
      T.Isomorphic T' → c T = c T' := fun h =>
    FurtherNotions.SurfaceDeformation.value_eq_of_isomorphic k hθ (v := c)
      (fun h => h_space (Relation.EqvGen.rel _ _ h))
      (fun h => sub_eq_zero.1 (by
        simpa [Fin.sum_univ_two, sub_eq_add_neg] using h_cube _ _ h)) h
  have hadd := SkeinCat.lift_additive k θ (fun X => Ψ.base hP X) c h_iso h_stack h_vert h_cube
  have hlin := SkeinCat.lift_linear k θ (fun X => Ψ.base hP X) c h_iso h_stack h_vert h_cube
  let Φ := SkeinCat.lift k θ (fun X => Ψ.base hP X) c h_iso h_stack h_vert h_cube
  have : Φ.Additive := hadd
  have : Φ.Linear k := hlin
  refine ⟨Φ, hadd, hlin, ?_⟩
  let e : ∀ W (hW : P W), SkeinCat.inclusion k θ (hP.le W hW) ⋙ Φ ≅ Ψ.app W hW := fun W hW =>
    NatIso.ofComponents (fun A => Ψ.baseIso hP
      ((show SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) W C from A.as.as).inclusion (hP.le W hW)) hW
      (show SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) W C from A.as.as).mem_surface) (by
      intro A B f
      have := SkeinCat.inclusion_additive k θ (C := C) (hP.le W hW)
      have := Ψ.additive W hW
      refine SkeinCat.naturality_of_homMk (F := SkeinCat.inclusion k θ (hP.le W hW) ⋙ Φ)
        (G := Ψ.app W hW) (fun r g => ?_) (Ψ.map_smul hW)
        (fun A => (Ψ.baseIso hP ((show SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) W C from A.as.as).inclusion
          (hP.le W hW)) hW (show SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) W C from A.as.as).mem_surface).hom)
        (fun T => ?_) f
      · show Φ.map ((SkeinCat.inclusion k θ (hP.le W hW)).map (r • g)) = _
        rw [SkeinCat.inclusion_map_smul k θ (hP.le W hW) r g]
        exact Functor.map_smul _ _ _
      · rw [Functor.comp_map, SkeinCat.inclusion_map_homMk]
        refine (congrArg (fun g => CategoryStruct.comp g _) ((SkeinCat.lift_map_homMk k θ _ c
          h_iso h_stack h_vert h_cube _).trans (hsingle hW T))).trans ?_
        exact ((Category.assoc _ _ _).trans (congrArg (CategoryStruct.comp _)
          ((Category.assoc _ _ _).trans ((congrArg (CategoryStruct.comp _)
            (Iso.inv_hom_id _)).trans (Category.comp_id _))))))
  have he : ∀ {V W : Opens M} (hV : P V) (hW : P W) (h : V ≤ W) (A : SkeinCat k θ V),
      (e W hW).hom.app ((SkeinCat.inclusion k θ h).obj A) ≫ (Ψ.iso hV hW h).hom.app A =
        (e V hV).hom.app A := by
    intro V W hV hW h A
    let X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) V C := A.as.as
    exact (congrArg (CategoryStruct.comp _)
      (Ψ.transport_of_le (X.inclusion ((hP.le W hW).trans' h)) hP hW hV
        (fun a ha => h (X.mem_surface a ha)) X.mem_surface h).symm).trans
      (Ψ.baseIso_transport hP _ hW _ hV _)
  have hid : ∀ {V W : Opens M} (hV : P V) (hW : P W) (h : V ≤ W) (A : SkeinCat k θ V),
      ((SkeinSystem.restrict Φ hP.le).iso hV hW h).hom.app A = 𝟙 _ := fun {V W} hV hW h A => by
    simp [SkeinSystem.restrict, eqToHom_map]
    rfl
  have key : ∀ {A B D : E} (a : A ≅ B) (d : A ≅ D) (b : B ⟶ D),
      a.hom ≫ b = d.hom → b ≫ d.inv = a.inv := fun a d b h => by
    rw [Iso.comp_inv_eq, ← h, Iso.inv_hom_id_assoc]
  let f : SkeinSystem.restrict Φ hP.le ⟶ Ψ :=
    { app := fun W hW => (e W hW).hom
      comm := fun {V W} hV hW h A =>
        ((congrArg (fun g => CategoryStruct.comp g _) (hid hV hW h A)).trans
          (Category.id_comp _)).trans (he hV hW h A).symm }
  exact ⟨f, { app := fun W hW => (e W hW).inv
              comm := fun {V W} hV hW h A =>
                ((key ((e W hW).app ((SkeinCat.inclusion k θ h).obj A)) ((e V hV).app A) _ (he hV hW h A)).trans
                  (Category.comp_id _).symm).trans
                    (congrArg (CategoryStruct.comp _) (hid hV hW h A)).symm },
    SkeinSystem.Hom.ext (funext fun W => funext fun hW => (e W hW).hom_inv_id),
    SkeinSystem.Hom.ext (funext fun W => funext fun hW => (e W hW).inv_hom_id)⟩

/-- **Transformations are local.** Compatible transformations on the members of a basis between
the restrictions of two linear functors come from exactly one on the surface, given chains for
all diagrams. -/
theorem SkeinSystem.restrictMap_bijective (hP : IsFineBasisOn U P)
    (exists_chain : ∀ {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (T : SurfaceDiagram U X Y),
      ∃ L : SurfaceChain P X Y, L.toHom k hP.le = T.toHom k)
    {F G : SkeinCat k θ U ⥤ E} [F.Additive] [F.Linear k] [G.Additive] [G.Linear k] :
    Function.Bijective (fun η : F ⟶ G => SkeinSystem.restrictMap F hP.le η) := by
  let app : ∀ (α : SkeinSystem.restrict F hP.le ⟶ SkeinSystem.restrict G hP.le)
      (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C),
      F.obj (SkeinCat.obj k θ X) ⟶ G.obj (SkeinCat.obj k θ X) := fun α X =>
    (α.app _ (SkeinSystem.baseMember_mem hP X)).app
      (SkeinCat.obj k θ (X.restrict _ (SkeinSystem.mem_baseMember hP X)))
  have hα : ∀ (α : SkeinSystem.restrict F hP.le ⟶ SkeinSystem.restrict G hP.le) {V W : Opens M}
      (hV : P V) (hW : P W) (h : V ≤ W) (A : SkeinCat k θ V),
      (α.app W hW).app ((SkeinCat.inclusion k θ h).obj A) = (α.app V hV).app A := by
    intro α V W hV hW h A
    have e := α.comm hV hW h A
    simp [SkeinSystem.restrict, eqToHom_map] at e
    exact ((Category.comp_id _).symm.trans e.symm).trans (Category.id_comp _)
  have happ : ∀ (α : SkeinSystem.restrict F hP.le ⟶ SkeinSystem.restrict G hP.le)
      (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) {W : Opens M} (hW : P W)
      (hX : ∀ a ∈ X.pts, a.1.proj ∈ W),
      app α X = (α.app W hW).app (SkeinCat.obj k θ (X.restrict W hX)) := by
    intro α X W hW hX
    obtain ⟨V, hV, hXV, h₁, h₂⟩ := SkeinSystem.exists_below X hP
      (SkeinSystem.baseMember_mem hP X) (SkeinSystem.mem_baseMember hP X) hX
    exact (hα α hV _ h₁ (SkeinCat.obj k θ (X.restrict V hXV))).trans
      (hα α hV hW h₂ (SkeinCat.obj k θ (X.restrict V hXV))).symm
  have hchain : ∀ (α : SkeinSystem.restrict F hP.le ⟶ SkeinSystem.restrict G hP.le)
      {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (L : SurfaceChain P X Y),
      F.map ((SkeinCat.proj k θ U).map (L.toHom k hP.le)) ≫ app α Y =
        app α X ≫ G.map ((SkeinCat.proj k θ U).map (L.toHom k hP.le)) := by
    intro α X Y L
    induction L with
    | nil X =>
      exact ((congrArg (fun g => CategoryStruct.comp g (app α X))
        ((congrArg F.map ((SkeinCat.proj k θ U).map_id _)).trans (F.map_id _))).trans
          (Category.id_comp _)).trans ((congrArg (CategoryStruct.comp (app α X))
        ((congrArg G.map ((SkeinCat.proj k θ U).map_id _)).trans (G.map_id _))).trans
          (Category.comp_id _)).symm
    | @cons X Y Z W hW hX hY T L ih =>
      have e : F.map (SkeinCat.homMk k θ (T.inclusion (hP.le W hW))) ≫ app α Y =
          app α X ≫ G.map (SkeinCat.homMk k θ (T.inclusion (hP.le W hW))) := by
        rw [happ α X hW hX, happ α Y hW hY]
        have n := (α.app W hW).naturality (SkeinCat.homMk k θ T)
        simp only [SkeinSystem.restrict, Functor.comp_map,
          SkeinCat.inclusion_map_homMk] at n
        exact n
      have em : ∀ (K : SkeinCat k θ U ⥤ E), K.map ((SkeinCat.proj k θ U).map
          ((SurfaceChain.cons W hW hX hY T L).toHom k hP.le)) =
          K.map (SkeinCat.homMk k θ (T.inclusion (hP.le W hW))) ≫
            K.map ((SkeinCat.proj k θ U).map (L.toHom k hP.le)) := fun K =>
        (congrArg K.map ((SkeinCat.proj k θ U).map_comp _ _)).trans (K.map_comp _ _)
      refine (congrArg (fun g => CategoryStruct.comp g (app α Z)) (em F)).trans
        (Eq.trans ?_ (congrArg (CategoryStruct.comp (app α X)) (em G)).symm)
      exact (((Category.assoc _ _ _).trans (congrArg (CategoryStruct.comp _) ih)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (fun f => CategoryStruct.comp f _) e))).trans
          (Category.assoc _ _ _)
  refine ⟨fun β γ h => NatTrans.ext (funext fun A => ?_), fun α => ⟨{
    app := fun A => app α A.as.as
    naturality := fun A B f =>
      SkeinCat.naturality_of_homMk (Functor.map_smul F · ·) (Functor.map_smul G · ·)
        (fun A => app α A.as.as) (fun T => ?_) f }, ?_⟩⟩
  · exact congrArg (fun ρ : SkeinSystem.restrict F hP.le ⟶ SkeinSystem.restrict G hP.le =>
      (ρ.app _ (SkeinSystem.baseMember_mem hP A.as.as)).app (SkeinCat.obj k θ
        ((show SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C from A.as.as).restrict _
          (SkeinSystem.mem_baseMember hP A.as.as)))) h
  · obtain ⟨L, hL⟩ := exists_chain T
    have e := hchain α L
    rw [hL] at e
    exact e
  · refine SkeinSystem.Hom.ext (funext fun W => funext fun hW => NatTrans.ext (funext fun A => ?_))
    exact happ α ((show SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) W C from A.as.as).inclusion (hP.le W hW)) hW
      (show SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) W C from A.as.as).mem_surface

end RibbonGraphB

end
