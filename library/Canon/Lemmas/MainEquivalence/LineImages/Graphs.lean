import Canon.Lemmas.MainEquivalence.LineImages.AffineTower
import Canon.Lemmas.MainEquivalence.LineImages.Lifts

/-!
# Graphs of maps from affine spaces

Let `z` be a map from a family of affine spaces over `B` to a prestack `X` over `B`.  Its graph is a
section of the family of affine spaces over `X`.  Its points are those where two maps to `X` agree.

## Main results

* `SatakeTheory.MainEquivalence.exists_graph`: the graph.
* `SatakeTheory.MainEquivalence.exists_graph_hom_iff`: its points.
* `SatakeTheory.MainEquivalence.exists_graph_hom_of_hom`: the graph after a base change along the map.
-/

noncomputable section

universe u

open CategoryTheory Limits
open DerivedGeometry (ClassicalPrestack)

namespace SatakeTheory.MainEquivalence

section Arrows

variable {C : Type*} [Category* C] {a b c : C}

/-- Equalities before an arrow do not change it as an arrow. -/
theorem arrow_eqToHom_comp (h : a = b) (g : b ⟶ c) : Arrow.mk (eqToHom h ≫ g) = Arrow.mk g := by
  subst h
  rw [eqToHom_refl, Category.id_comp]

/-- Equalities after an arrow do not change it as an arrow. -/
theorem arrow_comp_eqToHom (g : a ⟶ b) (h : b = c) : Arrow.mk (g ≫ eqToHom h) = Arrow.mk g := by
  subst h
  rw [eqToHom_refl, Category.comp_id]

/-- Equalities are identities as arrows. -/
theorem arrow_eqToHom (h : a = b) : Arrow.mk (eqToHom h) = Arrow.mk (𝟙 b) := by
  subst h
  rfl

end Arrows

variable {k : Type u} [CommRing k] {X B : ClassicalPrestack k}

/-- Maps between points of a family of affine spaces are determined by maps of the base. -/
instance faithful_affineTowerProj (X : ClassicalPrestack k) (d : ℕ) :
    (affineTowerProj X d).toFunctor.Faithful := by
  induction d with
  | zero => exact inferInstanceAs (𝟭 X.obj).Faithful
  | succ d ih =>
    exact inferInstanceAs (CategoryOfElements.π _ ⋙ (affineTowerProj X d).toFunctor).Faithful

/-- Arrows over identities. -/
theorem arrow_eq_of_isHomLift [B.p.Faithful] {b b' : B.obj} (g : b ⟶ b') (h : b = b') {R}
    [B.p.IsHomLift (𝟙 R) g] : Arrow.mk g = Arrow.mk (𝟙 b) := by
  subst h
  refine congrArg Arrow.mk (B.p.map_injective ?_)
  have := IsHomLift.fac' B.p (𝟙 R) g
  rw [this]
  simp

variable {f : X.toBasedCategory ⥤ᵇ B.toBasedCategory} {d : ℕ}
  {z : (affineTower B d).toBasedCategory ⥤ᵇ X.toBasedCategory}
  (hz : z.comp f = affineTowerProj B d)

include hz

/-- The graph. -/
theorem exists_graph :
    ∃ s : (affineTower B d).toBasedCategory ⥤ᵇ (affineTower X d).toBasedCategory,
      s.comp (affineTowerMap f d) = BasedFunctor.id _ ∧ s.comp (affineTowerProj X d) = z :=
  exists_lift_of_isPullback (isPullback_affineTowerMap f d) hz.symm

omit hz in
/-- Two arrows over the same map of algebras. -/
theorem exists_hom_of_arrows {a b a' c : X.obj} (φ : a ⟶ b) (φ' : a' ⟶ c) (h : a = a') {R}
    (hb : X.p.obj b = R) (hc : X.p.obj c = R)
    (e : X.p.map φ ≫ eqToHom (hb.trans hc.symm) = eqToHom (congrArg X.p.obj h) ≫ X.p.map φ') :
    ∃ g : b ⟶ c, X.p.IsHomLift (𝟙 R) g := by
  subst h hb
  obtain ⟨g, ⟨hg, -⟩, -⟩ := X.existsUnique_factor φ φ' (eqToHom hc.symm) (by simpa using e)
  exact ⟨g, IsHomLift.of_fac' X.p _ g rfl hc (by simp [hg])⟩

variable {s : (affineTower B d).toBasedCategory ⥤ᵇ (affineTower X d).toBasedCategory}
  (h₁ : s.comp (affineTowerMap f d) = BasedFunctor.id _) (h₂ : s.comp (affineTowerProj X d) = z)

include h₁ h₂

/-- The points of the graph. -/
theorem exists_graph_hom_iff [B.p.Faithful] (a : (affineTower X d).obj) :
    (∃ e, Nonempty (s.obj e ⟶ a)) ↔
      ∃ g : ((affineTowerMap f d).comp z).obj a ⟶ (affineTowerProj X d).obj a,
        X.p.IsHomLift (𝟙 ((affineTower X d).p.obj a)) g := by
  let F := affineTowerMap f d
  let q := affineTowerProj X d
  have h₁' (e) : F.obj (s.obj e) = e := congrArg (fun G => G.obj e) h₁
  have h₂' (e) : q.obj (s.obj e) = z.obj e := congrArg (fun G => G.obj e) h₂
  have h₃ : (F.comp (affineTowerProj B d)).obj a = (q.comp f).obj a := by
    rw [affineTowerMap_comp_proj f d]
  refine ⟨fun ⟨e, ⟨φ⟩⟩ => ?_, fun ⟨g, hg⟩ => ?_⟩
  · refine exists_hom_of_arrows ((F.comp z).map φ) (q.map φ)
      ((congrArg z.obj (h₁' e)).trans (h₂' e).symm) ((F.comp z).w_obj a) (q.w_obj a) ?_
    have e₁ := Functor.congr_hom (F.comp z).w φ
    have e₂ := Functor.congr_hom q.w φ
    rw [Functor.comp_map] at e₁ e₂
    rw [e₁, e₂]
    simp
  · have e : Arrow.mk (f.map (eqToHom (h₂' (F.obj a)) ≫ g)) =
        Arrow.mk (𝟙 (f.obj (z.obj (F.obj a)))) :=
      (congrArg f.mapArrow.obj (arrow_eqToHom_comp (h₂' (F.obj a)) g)).trans
        (arrow_eq_of_isHomLift (R := (affineTower X d).p.obj a) (f.map g)
          ((congrArg (fun G => G.obj (F.obj a)) hz).trans h₃))
    have e' : Arrow.mk ((affineTowerProj B d).map (eqToHom (h₁' (F.obj a)))) =
        Arrow.mk (𝟙 ((affineTowerProj B d).obj (F.obj a))) :=
      (congrArg (affineTowerProj B d).mapArrow.obj (arrow_eqToHom (h₁' (F.obj a)))).trans
        (congrArg Arrow.mk ((affineTowerProj B d).map_id _))
    have e'' := congrArg (fun G => Arrow.mk (𝟙 (G.obj (F.obj a)))) hz.symm
    obtain ⟨m, -⟩ := exists_hom_of_isPullback (isPullback_affineTowerMap f d)
      (x := s.obj (F.obj a)) (y := a) (e'.trans (e''.trans e.symm))
    exact ⟨_, ⟨m⟩⟩

omit hz h₁ in
/-- The graph is bijective on maps of points. -/
theorem bijective_graph_map (hff : ∀ a b, Function.Bijective (z.map : (a ⟶ b) → _))
    (a b : (affineTower B d).obj) : Function.Bijective (s.map : (a ⟶ b) → _) := by
  have e : s.toFunctor ⋙ (affineTowerProj X d).toFunctor = z.toFunctor :=
    congrArg (fun G => G.toFunctor) h₂
  have : (s.toFunctor ⋙ (affineTowerProj X d).toFunctor).Full := e ▸ ⟨fun f => (hff _ _).2 f⟩
  have : (s.toFunctor ⋙ (affineTowerProj X d).toFunctor).Faithful := e ▸ ⟨fun h => (hff _ _).1 h⟩
  have := Functor.Full.of_comp_faithful s.toFunctor (affineTowerProj X d).toFunctor
  have := Functor.Faithful.of_comp s.toFunctor (affineTowerProj X d).toFunctor
  exact ⟨s.toFunctor.map_injective, s.toFunctor.map_surjective⟩

omit hz h₁ in
/-- The graph after a base change along the map. -/
theorem exists_graph_hom_of_hom
    {δ : (affineTower B d).toBasedCategory ⥤ᵇ (affineTower (affineTower B d) d).toBasedCategory}
    (h₃ : δ.comp (affineTowerMap z d) = s) (h₄ : δ.comp (affineTowerProj _ d) = BasedFunctor.id _)
    {e : (affineTower B d).obj} {y : (affineTower (affineTower B d) d).obj}
    (hff : Function.Surjective (z.map : (e ⟶ (affineTowerProj _ d).obj y) → _))
    (g : s.obj e ⟶ (affineTowerMap z d).obj y) : ∃ e', Nonempty (δ.obj e' ⟶ y) := by
  let q := affineTowerProj X d
  let r := affineTowerProj (affineTower B d) d
  have h₂' (e) : q.obj (s.obj e) = z.obj e := congrArg (fun G => G.obj e) h₂
  have h₃' (e) : (affineTowerMap z d).obj (δ.obj e) = s.obj e := congrArg (fun G => G.obj e) h₃
  have h₄' (e) : r.obj (δ.obj e) = e := congrArg (fun G => G.obj e) h₄
  have h₅ : ((affineTowerMap z d).comp q).obj y = (r.comp z).obj y := by
    rw [affineTowerMap_comp_proj z d]
  obtain ⟨m, hm⟩ := hff (eqToHom (h₂' e).symm ≫ q.map g ≫ eqToHom h₅)
  obtain ⟨n, -⟩ := exists_hom_of_isPullback (isPullback_affineTowerMap z d) (x := δ.obj e) (y := y)
    (p := eqToHom (h₃' e) ≫ g) (q := eqToHom (h₄' e) ≫ m)
    ((congrArg q.mapArrow.obj (arrow_eqToHom_comp (h₃' e) g)).trans
      (.trans ((arrow_comp_eqToHom (q.map g) h₅).symm.trans ((arrow_eqToHom_comp _ _).symm.trans
        (congrArg Arrow.mk hm.symm)))
          (congrArg z.mapArrow.obj (arrow_eqToHom_comp (h₄' e) m)).symm))
  exact ⟨e, ⟨n⟩⟩

end SatakeTheory.MainEquivalence

end
