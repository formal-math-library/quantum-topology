/-
Theories of paths from the isomorphisms of regular paths.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Transport.Proofs.PathTheory

/-!
# Theories of regular paths

The isomorphisms between the objects of two paths are often given for the regular paths of one datum
only, and these do not extend along curves of marked surfaces.  If near any two paths the
isomorphisms between regular ones are constant, they define isomorphisms for all paths of all data.
If they are also constant near continuous paths over curves of marked surfaces, there is a theory of
paths.

## Main definitions

* `RefinedNotions.SignedNaturality.RegularTheory`: the isomorphisms of regular paths.
* `RefinedNotions.SignedNaturality.RegularTheory.pathIso`: those of all paths.
* `RefinedNotions.SignedNaturality.RegularTheory.IsContinuous.pathTheory`: the theory of paths.

## Main results

* `RefinedNotions.SignedNaturality.RegularTheory.pathIso_trans`: the isomorphisms compose.
-/

open CategoryTheory Set Filter Topology HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality (PathDatum LowPath IsContinuousDatum IsContinuousCurve)
open scoped ContDiff ENNReal Manifold

universe u v

noncomputable section

namespace RefinedNotions.SignedNaturality

section Sigma

variable {C : Type u} [Category.{v} C]

/-- An isomorphism with its two objects. -/
abbrev sigmaIso {A B : C} (e : A ≅ B) : Σ Z : C × C, Z.1 ≅ Z.2 :=
  ⟨(A, B), e⟩

/-- An isomorphism that corresponds to another one along two identities. -/
theorem sigmaIso_eq_of_trans_eq {A B Z A' B' Z' : C} {a : A ≅ B} {b : A' ≅ B'} {f : A ≅ A'}
    {g : B ≅ B'} (ha : sigmaIso a = sigmaIso (Iso.refl Z))
    (hb : sigmaIso b = sigmaIso (Iso.refl Z')) (h : f ≪≫ b = a ≪≫ g) (h₁ : Z = A) (h₂ : A' = Z') :
    sigmaIso g = sigmaIso (eqToIso h₁ ≪≫ f ≪≫ eqToIso h₂) := by
  subst h₁ h₂
  obtain ⟨ha₁, ha₂⟩ := Sigma.mk.inj ha
  obtain ⟨hb₁, hb₂⟩ := Sigma.mk.inj hb
  obtain rfl : B = Z := congrArg Prod.snd ha₁
  obtain rfl : B' = A' := congrArg Prod.snd hb₁
  rw [eq_of_heq ha₂, eq_of_heq hb₂, Iso.refl_trans, Iso.trans_refl] at h
  simp [h]

/-- Composites of isomorphisms that are equal to two others with equal middle objects. -/
theorem sigmaIso_trans_eq {A B Z A' B' B'' Z' : C} {f : A ≅ B} {g : B ≅ Z} {f' : A' ≅ B'}
    {g' : B'' ≅ Z'} (hf : sigmaIso f = sigmaIso f') (hg : sigmaIso g = sigmaIso g') (h : B' = B'') :
    sigmaIso (f ≪≫ g) = sigmaIso (f' ≪≫ eqToIso h ≪≫ g') := by
  subst h
  rw [eqToIso_refl, Iso.refl_trans]
  exact CoherentFamily.sigma_comp_eq hf hg

end Sigma

variable {D : PointedDiagram} [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- The paths over a marked surface. -/
abbrev SurfacePath (D : PointedDiagram) (X : MarkedSurface D.Surface) : Type :=
  EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace X.Carrier D.d)

/-- A *theory of regular paths*: objects for all paths over marked surfaces, and coherent
isomorphisms between those of the regular paths of one datum over one surface.  They do not depend
on the data and are constant near any two paths. -/
structure RegularTheory (S : Set D.Generator) (C : Type u) [Category.{v} C] where
  /-- The object of a path. -/
  obj {X : MarkedSurface D.Surface} (P : SurfacePath D X) : C
  /-- The regular paths of the data `A`. -/
  IsRegular (A : AnalyticData D) {X : MarkedSurface D.Surface} (P : SurfacePath D X) : Prop
  exists_isRegular {X : MarkedSurface D.Surface} {A : AnalyticData D} (r : LowPath A 3 S X)
    {O : Set (SurfacePath D X)} (hO : O ∈ 𝓝 r.1) : ∃ P ∈ O, IsRegular A P
  exists_common (X : MarkedSurface D.Surface) (A A' A'' : AnalyticData D) :
    ∃ P : SurfacePath D X, IsRegular A P ∧ IsRegular A' P ∧ IsRegular A'' P
  /-- The isomorphism of two regular paths of one datum. -/
  change {X : MarkedSurface D.Surface} {A : AnalyticData D} {P P' : SurfacePath D X}
    (h : IsRegular A P) (h' : IsRegular A P') : obj P ≅ obj P'
  change_trans {X : MarkedSurface D.Surface} {A : AnalyticData D} {P P' P'' : SurfacePath D X}
    (h : IsRegular A P) (h' : IsRegular A P') (h'' : IsRegular A P'') :
    change h h' ≪≫ change h' h'' = change h h''
  change_eq {X : MarkedSurface D.Surface} {A A' : AnalyticData D} {P P' : SurfacePath D X}
    (h : IsRegular A P) (h' : IsRegular A P') (g : IsRegular A' P) (g' : IsRegular A' P') :
    change h h' = change g g'
  exists_change_eq {X : MarkedSurface D.Surface} {A : AnalyticData D} (r r' : LowPath A 3 S X) :
    ∃ e : obj r.1 ≅ obj r'.1, ∀ᶠ q in 𝓝 r.1 ×ˢ 𝓝 r'.1, ∀ (h : IsRegular A q.1)
      (h' : IsRegular A q.2), sigmaIso (change h h') = sigmaIso e

namespace RegularTheory

variable {S : Set D.Generator} {C : Type u} [Category.{v} C] (F : RegularTheory S C)
  {X : MarkedSurface D.Surface}

section Data

variable {A A' A'' : AnalyticData D} {P P' P'' Q : SurfacePath D X} (h : F.IsRegular A P)
  (h' : F.IsRegular A' P') (h'' : F.IsRegular A'' P'')

/-- The isomorphism of a regular path with itself. -/
theorem change_self (g : F.IsRegular A P) : F.change h g = Iso.refl _ := by
  have e := F.change_trans h g h
  exact Iso.ext (by simpa using congrArg (fun e => (F.change h g).inv ≫ e.hom) e)

/-- The isomorphism of two regular paths of any data: through a common path. -/
def iso : F.obj P ≅ F.obj P' :=
  F.change h (F.exists_common X A A' A').choose_spec.1 ≪≫
    F.change (F.exists_common X A A' A').choose_spec.2.1 h'

/-- Every common path gives this isomorphism. -/
theorem iso_eq (g : F.IsRegular A Q) (g' : F.IsRegular A' Q) :
    F.iso h h' = F.change h g ≪≫ F.change g' h' := by
  have e := (F.exists_common X A A' A').choose_spec
  rw [← F.change_trans h e.1 g, Iso.trans_assoc, F.change_eq e.1 g e.2.1 g', F.change_trans]
  rfl

/-- The isomorphism of two paths of one datum. -/
theorem iso_eq_change (g : F.IsRegular A P'') : F.iso h g = F.change h g := by
  rw [F.iso_eq h g h h, F.change_self, Iso.refl_trans]

/-- The isomorphism of a path with itself. -/
theorem iso_self (g : F.IsRegular A' P) : F.iso h g = Iso.refl _ := by
  rw [F.iso_eq h g h g, F.change_self, F.change_self, Iso.refl_trans]

/-- The isomorphisms compose. -/
theorem iso_trans : F.iso h h' ≪≫ F.iso h' h'' = F.iso h h'' := by
  obtain ⟨Q, g, g', g''⟩ := F.exists_common X A A' A''
  rw [F.iso_eq h h' g g', F.iso_eq h' h'' g' g'', F.iso_eq h h'' g g'', Iso.trans_assoc,
    ← Iso.trans_assoc (F.change g' h'), F.change_trans, F.change_self, Iso.refl_trans]

end Data

/-- The isomorphisms are constant near any two paths. -/
theorem exists_iso_eq {A : AnalyticData D} (r r' : LowPath A 3 S X) :
    ∃ e : F.obj r.1 ≅ F.obj r'.1, ∀ᶠ q in 𝓝 r.1 ×ˢ 𝓝 r'.1, ∀ (h : F.IsRegular A q.1)
      (h' : F.IsRegular A q.2), sigmaIso (F.iso h h') = sigmaIso e := by
  simpa only [iso_eq_change] using F.exists_change_eq r r'

/-- **Near a path** the isomorphisms of regular paths are identities. -/
theorem eventually_iso_eq_refl (r : PathDatum S X) :
    ∀ᶠ q in 𝓝 r.2.1 ×ˢ 𝓝 r.2.1, ∀ (h : F.IsRegular r.1 q.1) (h' : F.IsRegular r.1 q.2),
      sigmaIso (F.iso h h') = sigmaIso (Iso.refl (F.obj r.2.1)) := by
  obtain ⟨e, he⟩ := F.exists_iso_eq r.2 r.2
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_prod_iff.1 he
  obtain ⟨P, hP, h⟩ := F.exists_isRegular r.2 (inter_mem hU hV)
  have h₁ := hUV (mk_mem_prod hP.1 hP.2) h h
  rw [F.iso_self] at h₁
  obtain ⟨h₂, h₃⟩ := Sigma.mk.inj h₁
  have key : ∀ {A B : C} (e' : B ≅ B), A = B → HEq (Iso.refl A) e' → e' = Iso.refl B := by
    rintro A _ e' rfl h
    exact (eq_of_heq h).symm
  rw [key e (congrArg Prod.fst h₂) h₃] at he
  exact he

/-- Near every path there is a regular one from which the isomorphisms are identities. -/
theorem exists_near (r : PathDatum S X) : ∃ (P : SurfacePath D X) (h : F.IsRegular r.1 P),
    F.obj P = F.obj r.2.1 ∧ ∀ᶠ P' in 𝓝 r.2.1, ∀ h' : F.IsRegular r.1 P',
      sigmaIso (F.iso h h') = sigmaIso (Iso.refl (F.obj r.2.1)) := by
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_prod_iff.1 (F.eventually_iso_eq_refl r)
  obtain ⟨P, hP, h⟩ := F.exists_isRegular r.2 (inter_mem hU hV)
  exact ⟨P, h, congrArg (fun s => s.1.1) (hUV (mk_mem_prod hP.1 hP.2) h h),
    mem_of_superset hV fun P' hP' => hUV (mk_mem_prod hP.1 hP') h⟩

/-- The isomorphism of two paths: that of regular paths near them. -/
def pathIso (r r' : PathDatum S X) : F.obj r.2.1 ≅ F.obj r'.2.1 :=
  eqToIso (F.exists_near r).choose_spec.choose_spec.1.symm ≪≫
    F.iso (F.exists_near r).choose_spec.choose (F.exists_near r').choose_spec.choose ≪≫
      eqToIso (F.exists_near r').choose_spec.choose_spec.1

/-- The isomorphisms compose. -/
theorem pathIso_trans (r r' r'' : PathDatum S X) :
    F.pathIso r r' ≪≫ F.pathIso r' r'' = F.pathIso r r'' := by
  simp only [pathIso, Iso.trans_assoc]
  rw [← Iso.trans_assoc (eqToIso _) (eqToIso _), eqToIso_trans, eqToIso_refl, Iso.refl_trans,
    ← Iso.trans_assoc (F.iso _ _) (F.iso _ _), F.iso_trans]

/-- **The isomorphism of two paths** is that of all regular paths near them. -/
theorem eventually_iso_eq_pathIso (r r' : PathDatum S X) :
    ∀ᶠ q in 𝓝 r.2.1 ×ˢ 𝓝 r'.2.1, ∀ (h : F.IsRegular r.1 q.1) (h' : F.IsRegular r'.1 q.2),
      sigmaIso (F.iso h h') = sigmaIso (F.pathIso r r') := by
  have e := (F.exists_near r).choose_spec.choose_spec
  have e' := (F.exists_near r').choose_spec.choose_spec
  filter_upwards [prod_mem_prod e.2 e'.2] with q hq h h'
  exact sigmaIso_eq_of_trans_eq (hq.1 h) (hq.2 h') ((F.iso_trans _ _ _).trans
    (F.iso_trans _ _ _).symm) e.1.symm e'.1

/-- The isomorphisms of regular paths are constant near continuous paths, and any two data have
continuous paths in common that are limits of common regular paths. -/
structure IsContinuous : Prop where
  exists_common (A A' : AnalyticData D) {c : ℝ → MarkedSurface D.Surface}
    (hc : IsSurfaceFamily univ fun t => (c t).map) :
    ∃ (r : ∀ t, LowPath A 3 S (c t)) (r' : ∀ t, LowPath A' 3 S (c t)),
      (IsContinuousCurve A.nearDiagonal c fun t => (r t).1) ∧
      (IsContinuousCurve A'.nearDiagonal c fun t => (r' t).1) ∧ ∀ t, (r t).1 = (r' t).1 ∧
        ∀ O ∈ 𝓝 (r t).1, ∃ P ∈ O, F.IsRegular A P ∧ F.IsRegular A' P
  eventually_change_eq {A : AnalyticData D} {c : ℝ → MarkedSurface D.Surface}
    {r r' : ∀ t, LowPath A 3 S (c t)} (hr : IsContinuousCurve A.nearDiagonal c fun t => (r t).1)
    (hr' : IsContinuousCurve A.nearDiagonal c fun t => (r' t).1) :
    ∃ e : F.obj (r 0).1 ≅ F.obj (r' 0).1, ∀ᶠ t in 𝓝 0, ∀ᶠ q in 𝓝 (r t).1 ×ˢ 𝓝 (r' t).1,
      ∀ (h : F.IsRegular A q.1) (h' : F.IsRegular A q.2), sigmaIso (F.change h h') = sigmaIso e

variable {F}

/-- **The theory of all paths.** -/
def IsContinuous.pathTheory (hF : F.IsContinuous) : PathTheory S C where
  obj r := F.obj r.2.1
  pathIso := F.pathIso
  pathIso_trans := F.pathIso_trans
  eventually_pathIso_eq {c r r'} := by
    rintro ⟨A, q, rfl, hq⟩ ⟨A', q', rfl, hq'⟩
    obtain ⟨s, s', hs, hs', hss⟩ := hF.exists_common A A' hq.isSurfaceFamily
    obtain ⟨e, he⟩ := hF.eventually_change_eq hq hs
    obtain ⟨e', he'⟩ := hF.eventually_change_eq hs' hq'
    have key : ∀ᶠ t in 𝓝 0, sigmaIso (F.pathIso ⟨A, q t⟩ ⟨A', q' t⟩) = sigmaIso (e ≪≫
        eqToIso (congrArg F.obj (hss 0).1) ≪≫ e') := by
      filter_upwards [he, he'] with t h h'
      obtain ⟨U, hU, V, hV, hUV⟩ := mem_prod_iff.1 h
      obtain ⟨U', hU', V', hV', hUV'⟩ := mem_prod_iff.1 h'
      obtain ⟨W, hW, W', hW', hWW⟩ := mem_prod_iff.1
        (F.eventually_iso_eq_pathIso ⟨A, q t⟩ ⟨A', q' t⟩)
      obtain ⟨P, hP, hA⟩ := F.exists_isRegular (q t) (inter_mem hU hW)
      obtain ⟨P', hP', hA'⟩ := F.exists_isRegular (q' t) (inter_mem hV' hW')
      obtain ⟨R, hR, hRA, hRA'⟩ := (hss t).2 _ (inter_mem hV ((hss t).1 ▸ hU'))
      have h₁ := hUV (mk_mem_prod hP.1 hR.1) hA hRA
      have h₂ := hUV' (mk_mem_prod hR.2 hP'.1) hRA' hA'
      rw [← hWW (mk_mem_prod hP.2 hP'.2) hA hA', ← F.iso_trans hA hRA hA',
        ← F.iso_trans hRA hRA' hA', F.iso_self, Iso.refl_trans, F.iso_eq_change, F.iso_eq_change]
      exact sigmaIso_trans_eq h₁ h₂ (congrArg F.obj (hss 0).1)
    filter_upwards [key] with t ht
    exact ht.trans key.self_of_nhds.symm

end RegularTheory

end RefinedNotions.SignedNaturality
