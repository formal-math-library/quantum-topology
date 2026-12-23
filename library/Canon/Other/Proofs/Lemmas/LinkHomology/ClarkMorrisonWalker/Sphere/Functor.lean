import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.MovieExistence
import Canon.Other.Proofs.Lemmas.Knot.GenericProjection
import Canon.Other.Proofs.Lemmas.Knot.ProjectionCode
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.PoleCongruence
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.Tracks
import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.Presentation

/-!
# The functor of links in the sphere

Let classes of movies make a functor on drawn links and let it forget the rotation loops of links
in space. Then it extends, in one way only, to links in the sphere and isotopies up to isotopy,
for any choice of isotopies to drawn links.

## Main definitions

* `ClarkMorrisonWalker.IsMovieFunctor`, `ClarkMorrisonWalker.ForgetsRotationLoops`.

## Main results

* `ClarkMorrisonWalker.IsMovieFunctor.existsUnique_sphereFunctor`.
-/

noncomputable section

open CategoryTheory Function Set

namespace Canon

open SphereIsotopy SphereTurn

/-- A link in space isotopic to another is joined to it by an isotopy off the pole. -/
theorem Link.IsIsotopic.exists_avoidsPole {A B : Link} (h : A.IsIsotopic B) :
    ∃ f : SphereIsotopy A.toSphereLink B.toSphereLink, f.AvoidsPole := by
  obtain ⟨e, ψ, k, hk⟩ := h
  let c : Fin A.numComponents → ℝ → ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun i s t => ψ.toFun (Real.smoothTransition s) (A.curve i t)
  have hinj : ∀ s, Injective (ψ.toFun s) := fun s => (LeftInverse.injective (ψ.left_inv s))
  have hd : ∀ i s t, deriv (c i s) t ≠ 0 := fun i s t h0 => A.deriv_ne_zero i t (by
    have hc : HasDerivAt (c i s) 0 t := h0 ▸
      ((ψ.smooth.comp (contDiff_const.prodMk (A.smooth i))).differentiable (by simp) t).hasDerivAt
    have hi : DifferentiableAt ℝ (ψ.invFun (Real.smoothTransition s)) (c i s t) :=
      (ψ.smooth_inv.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _
    have := hi.hasFDerivAt.comp_hasDerivAt t hc
    rw [map_zero, show ψ.invFun (Real.smoothTransition s) ∘ c i s = A.curve i from
      funext fun t => ψ.left_inv _ _] at this
    exact this.deriv)
  have hper : ∀ i s, Periodic (c i s) 1 := fun i s => (A.periodic i).comp _
  exact ⟨{
    curve := fun i s t => (toSphereThree (c i s t)).1
    norm_curve := fun i s t => mem_sphere_zero_iff_norm.1 (toSphereThree (c i s t)).2
    smooth := fun i => contDiff_coe_toSphereThree.comp (ψ.smooth.comp
      ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk ((A.smooth i).comp contDiff_snd)))
    periodic := fun i s t => by simp only [hper i s t]
    deriv_ne_zero := fun i s t => deriv_coe_toSphereThree_comp_ne_zero
      (((ψ.smooth.comp (contDiff_const.prodMk (A.smooth i))).differentiable (by simp)) t)
      (hd i s t)
    eq_imp := fun i j s t t' h =>
      A.eq_imp i j t t' (hinj _ (toSphereThree_injective (Subtype.ext h)))
    start_eq := fun i s hs => by
      funext t
      show (toSphereThree (ψ.toFun (Real.smoothTransition s) (A.curve i t))).1 = _
      rw [Real.smoothTransition.zero_of_nonpos hs, ψ.map_zero]
      rfl
    component := e
    reparam := k
    final_eq := fun i s t hs => by
      show (toSphereThree (ψ.toFun (Real.smoothTransition s) (A.curve i t))).1 = _
      rw [Real.smoothTransition.one_of_one_le hs]
      exact congrArg (fun x => (toSphereThree x).1) (hk i t) },
    fun i s t => toSphereThree_ne_pole _⟩

/-- Every link in space is joined off the pole to the link of a drawn diagram. -/
theorem Link.exists_drawnDiagram_avoidsPole (A : Link) :
    ∃ (X : DrawnDiagram) (a : SphereIsotopy X.link.toSphereLink A.toSphereLink), a.AvoidsPole := by
  obtain ⟨B, hAB, hg⟩ := A.exists_isIsotopic_isGeneric
  obtain ⟨D, hD⟩ := hg.exists_isProjectionOf
  obtain ⟨V⟩ := hD.nonempty_drawing
  obtain ⟨f, hf⟩ := hAB.exists_avoidsPole
  exact ⟨⟨B, D, V⟩, f.reverse, StaysIn.reverse (U := {pole}ᶜ) hf⟩

namespace ClarkMorrisonWalker

variable {R : Type} [CommRing R] {ω : Rˣ}
  {hsq : ∀ X : DrawnDiagram, IsSquareZero R ω X.diagram}

variable (hsq) in
/-- An assignment of classes of chain maps to morphisms between drawn links is functorial, is that
of any movie of an isotopic cobordism, and is of degree zero on tracks. -/
structure IsMovieFunctor (cls : ∀ X Y : DrawnDiagram, (X.link ⟶ Y.link) →
    (X.disorientedKh (hsq X) ⟶ Y.disorientedKh (hsq Y))) : Prop where
  map_id : ∀ X, cls X X (𝟙 X.link) = 𝟙 _
  map_comp : ∀ X Y Z f g, cls X Z (f ≫ g) = cls X Y f ≫ cls Y Z g
  eq_of_isMovieClass : ∀ X Y (S : CollaredCobordism X.link Y.link)
    (T : LinkCobordism X.link Y.link) Φ, S.toLinkCobordism.IsIsotopicRelBoundary T →
      IsMovieClass T Φ → cls X Y S.toHom = Φ
  isHomogeneous : ∀ X Y (S : CollaredCobordism X.link Y.link), S.toLinkCobordism.IsTrack →
    IsHomogeneousClass (cls X Y S.toHom) 0

variable {cls : ∀ X Y : DrawnDiagram, (X.link ⟶ Y.link) →
  (X.disorientedKh (hsq X) ⟶ Y.disorientedKh (hsq Y))}

variable (cls) in
/-- The classes forget the loops of rotations of links in space, seen from any drawn link isotopic
to the link: the sweep of a strand across infinity acts as the identity. -/
def ForgetsRotationLoops : Prop :=
  ∀ (X : DrawnDiagram) (A : Link) (a : SphereIsotopy X.link.toSphereLink A.toSphereLink)
    (p : ℝ → EuclideanSpace ℝ (Fin 4)) (hp : (SphereIsotopy.refl A.toSphereLink).IsPolePath p)
    (h : ((a.trans ((SphereIsotopy.refl A.toSphereLink).turn hp.toIsRestingPath)).trans
      a.reverse).AvoidsPole), cls X X (trackHom _ h) = 𝟙 _

variable (cls) in
/-- Two isotopies off the pole have the same class between any drawn links at their ends. -/
def HasSameClasses (L L' : SphereLink) (f g : SphereIsotopy L L') : Prop :=
  f.AvoidsPole ∧ g.AvoidsPole ∧
    ∀ (X Y : DrawnDiagram) (a : SphereIsotopy X.link.toSphereLink L)
      (b : SphereIsotopy L' Y.link.toSphereLink) (h : ((a.trans f).trans b).AvoidsPole)
      (h' : ((a.trans g).trans b).AvoidsPole), a.AvoidsPole → b.AvoidsPole →
      cls X Y (trackHom _ h) = cls X Y (trackHom _ h')

namespace IsMovieFunctor

variable (hF : IsMovieFunctor hsq cls)

include hF

omit hF in
theorem cls_eq_of_isIsotopicOff {X Y : DrawnDiagram}
    {f g : SphereIsotopy X.link.toSphereLink Y.link.toSphereLink} (h : f.IsIsotopicIn {pole}ᶜ g) :
    cls X Y (trackHom f h.staysIn_left) = cls X Y (trackHom g h.staysIn_right) :=
  congrArg (cls X Y) (trackHom_eq_of_isIsotopicOff _ _ h)

theorem cls_trans {X Y Z : DrawnDiagram}
    {f : SphereIsotopy X.link.toSphereLink Y.link.toSphereLink}
    {g : SphereIsotopy Y.link.toSphereLink Z.link.toSphereLink} (hf : f.AvoidsPole)
    (hg : g.AvoidsPole) :
    cls X Z (trackHom _ (hf.trans hg)) = cls X Y (trackHom f hf) ≫ cls Y Z (trackHom g hg) := by
  rw [trackHom_trans hf hg, hF.map_comp]

theorem cls_refl (X : DrawnDiagram) (h : (SphereIsotopy.refl X.link.toSphereLink).AvoidsPole) :
    cls X X (trackHom _ h) = 𝟙 _ := by
  rw [trackHom_refl, hF.map_id]

/-- Isotopies off the pole with the same classes form a congruence. -/
theorem isOffCongruence (hloop : ForgetsRotationLoops cls) :
    IsOffCongruence (HasSameClasses cls) where
  symm := fun ⟨hf, hg, h⟩ => ⟨hg, hf, fun X Y a b h₁ h₂ ha hb => (h X Y a b h₂ h₁ ha hb).symm⟩
  trans := fun {L L' f g k} ⟨hf, hg, h⟩ ⟨_, hk, h'⟩ =>
    ⟨hf, hk, fun X Y a b h₁ h₂ ha hb =>
      (h X Y a b h₁ ((ha.trans hg).trans hb) ha hb).trans (h' X Y a b _ h₂ ha hb)⟩
  of_isIsotopicOff := fun {L L' f g} h =>
    ⟨h.staysIn_left, h.staysIn_right, fun X Y a b _ _ ha hb =>
      cls_eq_of_isIsotopicOff
        (IsIsotopicIn.congr_right (U := {pole}ᶜ) hb (h.congr_left ha))⟩
  congr_left := fun {L L' L'' f g g'} hf hg hg' ⟨_, _, h⟩ =>
    ⟨hf.trans hg, hf.trans hg', fun X Y a b _ _ ha hb => by
      have e : ∀ {k : SphereIsotopy L' L''} (hk : k.AvoidsPole),
          cls X Y (trackHom ((a.trans (f.trans k)).trans b) ((ha.trans (hf.trans hk)).trans hb)) =
            cls X Y
              (trackHom (((a.trans f).trans k).trans b) (((ha.trans hf).trans hk).trans hb)) :=
        fun hk => cls_eq_of_isIsotopicOff (IsIsotopicIn.congr_right (U := {pole}ᶜ) hb
          (isIsotopicIn_trans_assoc (U := {pole}ᶜ) ha hf hk).symm)
      rw [e hg, e hg']
      exact h X Y (a.trans f) b _ _ (ha.trans hf) hb⟩
  congr_right := fun {L L' L'' f f' g} hf hf' hg ⟨_, _, h⟩ =>
    ⟨hf.trans hg, hf'.trans hg, fun X Y a b _ _ ha hb => by
      have e : ∀ {k : SphereIsotopy L L'} (hk : k.AvoidsPole),
          cls X Y (trackHom ((a.trans (k.trans g)).trans b) ((ha.trans (hk.trans hg)).trans hb)) =
            cls X Y
              (trackHom ((a.trans k).trans (g.trans b)) ((ha.trans hk).trans (hg.trans hb))) :=
        fun hk => cls_eq_of_isIsotopicOff
          ((IsIsotopicIn.congr_right (U := {pole}ᶜ) hb
            (isIsotopicIn_trans_assoc (U := {pole}ᶜ) ha hk hg).symm).trans
              (isIsotopicIn_trans_assoc (U := {pole}ᶜ) (ha.trans hk) hg hb))
      rw [e hf, e hf']
      exact h X Y a (g.trans b) _ _ ha (hg.trans hb)⟩
  turn_refl := fun {L p} hp hL => by
    obtain ⟨A, rfl⟩ := hL.exists_toSphereLink_eq
    have hr := avoidsPole_refl hL
    have ht := avoidsPole_turn _ hp
    refine ⟨ht, hr, fun X Y a b _ _ ha hb => ?_⟩
    obtain ⟨Z, z, hz⟩ := A.exists_drawnDiagram_avoidsPole
    have hz' : z.reverse.AvoidsPole := StaysIn.reverse (U := {pole}ᶜ) hz
    -- each side factors through the drawn link `Z`
    have key : ∀ {k : SphereIsotopy A.toSphereLink A.toSphereLink} (hk : k.AvoidsPole),
        cls X Y (trackHom ((a.trans k).trans b) ((ha.trans hk).trans hb)) =
          (cls X Z (trackHom (a.trans z.reverse) (ha.trans hz')) ≫
            cls Z Z (trackHom ((z.trans k).trans z.reverse) ((hz.trans hk).trans hz'))) ≫
              cls Z Y (trackHom (z.trans b) (hz.trans hb)) := fun {k} hk => by
      rw [← hF.cls_trans, ← hF.cls_trans]
      refine cls_eq_of_isIsotopicOff (IsIsotopicIn.symm ?_)
      -- `z.reverse` followed by `z` cancels twice
      have c₁ : ((a.trans z.reverse).trans z).IsIsotopicIn {pole}ᶜ a :=
        ((isIsotopicIn_trans_assoc (U := {pole}ᶜ) ha hz' hz).trans
          ((isIsotopicIn_reverse_trans (U := {pole}ᶜ) hz).congr_left ha)).trans
            (isIsotopicIn_trans_refl ha)
      have c₂ : (z.reverse.trans (z.trans b)).IsIsotopicIn {pole}ᶜ b :=
        ((isIsotopicIn_trans_assoc (U := {pole}ᶜ) hz' hz hb).symm.trans
          ((isIsotopicIn_reverse_trans (U := {pole}ᶜ) hz).congr_right hb)).trans
            (isIsotopicIn_refl_trans hb)
      have d₁ : ((a.trans z.reverse).trans ((z.trans k).trans z.reverse)).IsIsotopicIn {pole}ᶜ
          ((a.trans k).trans z.reverse) :=
        ((isIsotopicIn_trans_assoc (U := {pole}ᶜ) (ha.trans hz') (hz.trans hk) hz').symm.trans
          (IsIsotopicIn.congr_right (U := {pole}ᶜ) hz'
            ((isIsotopicIn_trans_assoc (U := {pole}ᶜ) (ha.trans hz') hz hk).symm.trans
              (c₁.congr_right hk))))
      exact ((IsIsotopicIn.congr_right (U := {pole}ᶜ) (hz.trans hb) d₁).trans
        (isIsotopicIn_trans_assoc (U := {pole}ᶜ) (ha.trans hk) hz' (hz.trans hb))).trans
          (c₂.congr_left (ha.trans hk))
    rw [key ht, key hr, hloop Z A z p hp]
    congr 2
    exact (hF.cls_refl Z (avoidsPole_refl (Link.avoidsPole_toSphereLink _))).symm.trans
      (cls_eq_of_isIsotopicOff ((IsIsotopicIn.congr_right (U := {pole}ᶜ) hz'
        (isIsotopicIn_trans_refl hz)).trans
        (isIsotopicIn_trans_reverse hz)).symm)

/-- Isotopies off the pole between drawn links that are isotopic in the sphere have equal
classes. -/
theorem cls_eq_of_isIsotopic (hloop : ForgetsRotationLoops cls) {X Y : DrawnDiagram}
    {f g : SphereIsotopy X.link.toSphereLink Y.link.toSphereLink} (hf : f.AvoidsPole)
    (hg : g.AvoidsPole) (h : f.IsIsotopic g) :
    cls X Y (trackHom f hf) = cls X Y (trackHom g hg) := by
  have hx := avoidsPole_refl X.link.avoidsPole_toSphereLink
  have hy := avoidsPole_refl Y.link.avoidsPole_toSphereLink
  have e : ∀ {k : SphereIsotopy X.link.toSphereLink Y.link.toSphereLink} (hk : k.AvoidsPole),
      cls X Y (trackHom k hk) =
        cls X Y (trackHom (((SphereIsotopy.refl _).trans k).trans (SphereIsotopy.refl _))
          ((hx.trans hk).trans hy)) := fun hk =>
    cls_eq_of_isIsotopicOff ((isIsotopicIn_trans_refl (U := {pole}ᶜ) (hx.trans hk)).trans
      (isIsotopicIn_refl_trans (U := {pole}ᶜ) hk)).symm
  rw [e hf, e hg]
  exact ((hF.isOffCongruence hloop).rel_of_isIsotopic hf hg h).2.2 X Y _ _ _ _ hx hy

/-- Links in the sphere and their isotopies up to isotopy have presentations, and exactly one
functor gives the classes of movies of presentations. -/
theorem existsUnique_sphereFunctor (hloop : ForgetsRotationLoops cls)
    (hmap : ∀ (X Y : DrawnDiagram) (T : LinkCobordism X.link Y.link)
      (J : LinkHomology.Movie T 0 X.drawing 1 Y.drawing),
        ∃ φ, J.IsDisorientedMovieMap R ω (hsq X) (hsq Y) φ)
    (X : SphereLink → DrawnDiagram) (σ : ∀ L, SphereIsotopy L (X L).link.toSphereLink) :
    (∀ (L L' : SphereLink) (f : SphereIsotopy L L'),
      ∃ T', IsSpherePresentation (σ L) (σ L') f T') ∧
    ∃! Kh : ∀ L L' : SphereLink, SphereIsotopy L L' →
        ((X L).disorientedKh (hsq (X L)) ⟶ (X L').disorientedKh (hsq (X L'))),
      (∀ L L' (f f' : SphereIsotopy L L'), f.IsIsotopic f' → Kh L L' f = Kh L L' f') ∧
      (∀ L, Kh L L (.refl L) = 𝟙 _) ∧
      (∀ L L' L'' (f : SphereIsotopy L L') (g : SphereIsotopy L' L''),
        Kh L L'' (f.trans g) = Kh L L' f ≫ Kh L' L'' g) ∧
      (∀ L L' (f : SphereIsotopy L L'), IsIso (Kh L L' f) ∧
        IsHomogeneousClass (Kh L L' f) 0) ∧
      ∀ L L' f T' Φ, IsSpherePresentation (σ L) (σ L') f T' → IsMovieClass T' Φ →
        Kh L L' f = Φ := by
  have hu : ∀ {A B : SphereLink} (f : SphereIsotopy A B), f.StaysIn univ :=
    fun _ _ _ _ => mem_univ _
  -- an isotopy in space that presents `f`
  let P : ∀ {L L' : SphereLink}, SphereIsotopy L L' →
      SphereIsotopy (X L).link.toSphereLink (X L').link.toSphereLink → Prop := fun {L L'} f g =>
    g.AvoidsPole ∧ ((σ L).trans g).IsIsotopicIn univ (f.trans (σ L'))
  have hP : ∀ {L L'} (f : SphereIsotopy L L'), ∃ g, P f g := fun {L L'} f => by
    obtain ⟨g, hg, hiso⟩ := ((σ L).reverse.trans (f.trans (σ L'))).exists_isIsotopic_avoidsPole
      (Link.avoidsPole_toSphereLink _) (Link.avoidsPole_toSphereLink _)
    refine ⟨g, hg, ((isIsotopic_iff.1 hiso).symm.congr_left (hu _)).trans ?_⟩
    exact ((isIsotopicIn_trans_assoc (hu _) (hu _) (hu _)).symm.trans
      ((isIsotopicIn_trans_reverse (hu _)).congr_right (hu _))).trans
        (isIsotopicIn_refl_trans (hu _))
  have hwd : ∀ {L L'} {f f' : SphereIsotopy L L'} {g g'}, f.IsIsotopicIn univ f' →
      ∀ (h : P f g) (h' : P f' g'),
        cls (X L) (X L') (trackHom g h.1) = cls (X L) (X L') (trackHom g' h'.1) :=
    fun {L L' f f' g g'} hff h h' => by
    refine hF.cls_eq_of_isIsotopic hloop h.1 h'.1 (isIsotopic_iff.2 ?_)
    have cancel : ∀ k : SphereIsotopy (X L).link.toSphereLink (X L').link.toSphereLink,
        ((σ L).reverse.trans ((σ L).trans k)).IsIsotopicIn univ k := fun k =>
      ((isIsotopicIn_trans_assoc (hu _) (hu _) (hu _)).symm.trans
        ((isIsotopicIn_reverse_trans (hu _)).congr_right (hu _))).trans
          (isIsotopicIn_refl_trans (hu _))
    exact ((cancel g).symm.trans (((h.2.trans (hff.congr_right (hu _))).trans h'.2.symm).congr_left
      (hu _))).trans (cancel g')
  have hpres : ∀ {L L'} (f : SphereIsotopy L L'), ∃ T', IsSpherePresentation (σ L) (σ L') f T' :=
    fun {L L'} f => by
    obtain ⟨g, hg, hiso⟩ := hP f
    obtain ⟨S, hS⟩ := exists_isTrackOf hg.middle (restsNearEnds_middle g)
    obtain ⟨T', hT', hJ⟩ := S.toLinkCobordism.exists_isotopic_movie (X L).drawing (X L').drawing
    exact ⟨T', S.toLinkCobordism, g.middle, hS, isIsotopic_iff.2
      (((isIsotopicIn_middle (hu g)).symm.congr_left (hu _)).trans hiso), hT', hJ⟩
  let Kh : ∀ L L' : SphereLink, SphereIsotopy L L' →
      ((X L).disorientedKh (hsq (X L)) ⟶ (X L').disorientedKh (hsq (X L'))) :=
    fun L L' f => cls (X L) (X L') (trackHom (hP f).choose (hP f).choose_spec.1)
  have hKh : ∀ {L L'} {f : SphereIsotopy L L'} {g} (h : P f g),
      Kh L L' f = cls (X L) (X L') (trackHom g h.1) :=
    fun h => hwd (.refl (hu _)) (hP _).choose_spec h
  have hclass : ∀ {L L' f T' Φ}, IsSpherePresentation (σ L) (σ L') f T' →
      IsMovieClass T' Φ → Kh L L' f = Φ := fun {L L' f T' Φ} ⟨T, g, hT, hiso, hTT, _⟩ hΦ => by
    have hg := avoidsPole_of_isTrackOf hT
    rw [hKh (g := g) ⟨hg, isIsotopic_iff.1 hiso⟩]
    exact hF.eq_of_isMovieClass _ _ (exists_isTrackOf hg.middle (restsNearEnds_middle g)).choose
      T' Φ ((isIsotopicRelBoundary_middle hT
        (exists_isTrackOf hg.middle (restsNearEnds_middle g)).choose_spec).symm.trans hTT) hΦ
  refine ⟨fun L L' f => hpres f, Kh, ⟨fun L L' f f' h => ?_, fun L => ?_, fun L L' L'' f g => ?_,
    fun L L' f => ⟨?_, ?_⟩, fun L L' f T' Φ => hclass⟩, fun Kh' hKh' => ?_⟩
  · exact hwd (isIsotopic_iff.1 h) (hP f).choose_spec (hP f').choose_spec
  · rw [hKh (g := SphereIsotopy.refl _) ⟨avoidsPole_refl (Link.avoidsPole_toSphereLink _),
      (isIsotopicIn_trans_refl (hu _)).trans (isIsotopicIn_refl_trans (hu _)).symm⟩, hF.cls_refl]
  · have h₁ := (hP f).choose_spec
    have h₂ := (hP g).choose_spec
    rw [hKh (g := (hP f).choose.trans (hP g).choose) ⟨h₁.1.trans h₂.1,
      ((((isIsotopicIn_trans_assoc (hu _) (hu _) (hu _)).symm.trans
        (h₁.2.congr_right (hu _))).trans (isIsotopicIn_trans_assoc (hu _) (hu _) (hu _))).trans
          (h₂.2.congr_left (hu _))).trans (isIsotopicIn_trans_assoc (hu _) (hu _) (hu _)).symm⟩,
      hF.cls_trans]
  · obtain ⟨hg, -⟩ := (hP f).choose_spec
    have hg' : (hP f).choose.reverse.AvoidsPole := StaysIn.reverse (U := {pole}ᶜ) hg
    refine ⟨cls _ _ (trackHom _ hg'), ?_, ?_⟩
    · rw [← hF.cls_trans hg hg', ← hF.cls_refl _ (avoidsPole_refl (Link.avoidsPole_toSphereLink _))]
      exact cls_eq_of_isIsotopicOff (isIsotopicIn_trans_reverse hg)
    · rw [← hF.cls_trans hg' hg, ← hF.cls_refl _ (avoidsPole_refl (Link.avoidsPole_toSphereLink _))]
      exact cls_eq_of_isIsotopicOff (isIsotopicIn_reverse_trans hg)
  · obtain ⟨hg, -⟩ := (hP f).choose_spec
    exact hF.isHomogeneous _ _ _ ⟨_, (exists_isTrackOf hg.middle
      (restsNearEnds_middle _)).choose_spec⟩
  · funext L L' f
    obtain ⟨T', hT'⟩ := hpres f
    obtain ⟨J⟩ : Nonempty (LinkHomology.Movie T' 0 (X L).drawing 1 (X L').drawing) := by
      obtain ⟨_, _, _, _, _, hJ⟩ := hT'
      exact hJ
    obtain ⟨φ, hφ⟩ := hmap _ _ _ J
    have hΦ : IsMovieClass (hX := hsq (X L)) (hY := hsq (X L')) T'
        ((HomotopyCategory.quotient _ _).map φ) := ⟨J, φ, hφ, rfl⟩
    exact (hKh'.2.2.2.2 L L' f T' _ hT' hΦ).trans (hclass hT' hΦ).symm

end IsMovieFunctor

end ClarkMorrisonWalker

end Canon

end
