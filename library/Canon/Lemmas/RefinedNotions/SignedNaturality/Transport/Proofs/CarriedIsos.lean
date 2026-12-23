/-
Diffeomorphisms carry the isomorphisms of the signed groups of paths to each other.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.FixedCircles
import Canon.Lemmas.RefinedNotions.SignedNaturality.Transport.Proofs.CarriedJoinings
import Canon.Lemmas.RefinedNotions.SignedNaturality.Transport.Proofs.CircleHoms
import Canon.Lemmas.RefinedNotions.SignedNaturality.Transport.Proofs.CopiedIsos

/-!
# Carried isomorphisms of paths

A diffeomorphism carries a path over one surface to a path over another one, and gives a morphism of
their signed groups.  These morphisms commute with the isomorphisms of the paths over one marked
surface.

## Main result

* `RefinedNotions.SignedNaturality.circlePathIso_comp_circleCarry`: the isomorphisms are carried along.
-/

open CategoryTheory Set Function Filter Topology HeegaardFloer HeegaardFloer.CurveFamily
open FloerAnalysis FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality hiding circleComplex
open FloerAnalysis.FlavourLevels (IsClassClosed)
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- Squares of morphisms that are equal with their objects. -/
theorem comp_eq_comp_of_sigmaHom_eq {C : Type*} [Category C] {A B A' B' A₁ B₁ A₁' B₁' : C}
    {f : A ⟶ B} {g : B ⟶ B'} {g' : A ⟶ A'} {f' : A' ⟶ B'} {f₁ : A₁ ⟶ B₁} {g₁ : B₁ ⟶ B₁'}
    {g₁' : A₁ ⟶ A₁'} {f₁' : A₁' ⟶ B₁'} (hf : sigmaHom f = sigmaHom f₁)
    (hg : sigmaHom g = sigmaHom g₁) (hg' : sigmaHom g' = sigmaHom g₁')
    (hf' : sigmaHom f' = sigmaHom f₁') (h : f ≫ g = g' ≫ f') : f₁ ≫ g₁ = g₁' ≫ f₁' := by
  obtain ⟨h₁, h₂⟩ := Sigma.mk.inj hf
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₁
  obtain ⟨h₃, h₄⟩ := Sigma.mk.inj hf'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₃
  obtain rfl := eq_of_heq h₂
  obtain rfl := eq_of_heq h₄
  obtain rfl := eq_of_heq (Sigma.mk.inj hg).2
  obtain rfl := eq_of_heq (Sigma.mk.inj hg').2
  exact h

/-- The morphisms of equal isomorphisms. -/
theorem sigmaHom_hom_eq_of_sigmaIso_eq {C : Type*} [Category C] {A B A' B' : C} {e : A ≅ B}
    {e' : A' ≅ B'} (h : sigmaIso e = sigmaIso e') : sigmaHom e.hom = sigmaHom e'.hom :=
  congrArg (fun s : Σ Z : C × C, Z.1 ≅ Z.2 => (⟨s.1, s.2.hom⟩ : Σ Z : C × C, Z.1 ⟶ Z.2)) h

/-- Equal morphisms. -/
theorem eqToHom_comp_eq_of_sigmaHom_eq {C : Type*} [Category C] {A B A' B' : C} {f : A ⟶ B}
    {f' : A' ⟶ B'} (h : sigmaHom f = sigmaHom f') (hA : A = A') (hB : B = B') :
    eqToHom hA ≫ f' = f ≫ eqToHom hB := by
  subst hA hB
  obtain rfl := eq_of_heq (Sigma.mk.inj h).2
  simp

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

section Near

variable {D : PointedDiagram} {S : Set D.Generator}

/-- Along continuous curves of paths the complexes of the regular paths nearby are constant. -/
theorem eventually_surfaceComplex_eq (hk : D.k = 1) (hS : IsDiscSetting D .hat S)
    {A : AnalyticData D} {c : ℝ → MarkedSurface D.Surface} {r : ∀ t, LowPath A 3 S (c t)}
    (hr : IsContinuousCurve A.nearDiagonal c fun t => (r t).1) (W : C(D.Surface, Circle))
    (m : Fin D.k) : ∀ᶠ t in 𝓝 0, ∀ᶠ P in 𝓝 (r t).1, IsSurfaceRegular A P →
      surfaceComplex D W m S P = surfaceComplex D W m S (r 0).1 := by
  obtain ⟨T⟩ := nonempty_nearbyMulti (Δ := twoFamiliesData A) hr.isSurfaceFamily
  obtain ⟨O, hO, h⟩ := exists_nhds_haveSameDiscs (M := twoFamilies D) T (i := 0) (j := 1)
    (by decide) hk (f := .hat) hS (P₀ := (r 0).1) ⟨isPath_surfaceData_iff.2 (r 0).2.1, (r 0).2.2⟩
  refine T.eventually_of ?_
  filter_upwards [h, eventually_nhds_pullbackPath_mem (M := twoFamilies D) T subset_rfl hr
    (fun t => (r t).2.1.1) hO] with a h hn
  filter_upwards [hn] with P hP hreg
  exact (h P hreg (hP hreg.path.1)).surfaceComplex_eq (by decide) W m

/-- The complexes of continuous curves of paths are constant. -/
theorem eventually_surfaceComplex_eq_zero (hk : D.k = 1) (hS : IsDiscSetting D .hat S)
    {A : AnalyticData D} {c : ℝ → MarkedSurface D.Surface} {r : ∀ t, LowPath A 3 S (c t)}
    (hr : IsContinuousCurve A.nearDiagonal c fun t => (r t).1) (W : C(D.Surface, Circle))
    (m : Fin D.k) : ∀ᶠ t in 𝓝 0,
      surfaceComplex D W m S (r t).1 = surfaceComplex D W m S (r 0).1 := by
  filter_upwards [eventually_surfaceComplex_eq hk hS hr W m] with t ht
  have h' := (eventually_surfaceComplex_eq hk hS (A := A) (c := fun _ => c t) (r := fun _ => r t)
    (isContinuousCurve_const (r t).2.1) W m).self_of_nhds
  obtain ⟨P, hP, h⟩ := exists_isSurfaceRegular_forall (A := fun _ : Unit => A) (B := A)
    (fun _ => subset_rfl) (r t).2.1 (fun _ => (r t).2.1) (inter_mem ht h')
  exact (hP.2 (h ())).symm.trans (hP.1 (h ()))

end Near

variable {P Q : PointedDiagram} {Φ : P.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q.Surface}
  {S : TupleSystem P} {a b : CircleFamily P} {ha : IsDiagramFamily P a}
  {hb : IsDiagramFamily P b} {hx : Crosses a b} {S' : TupleSystem Q} {a' b' : CircleFamily Q}
  {ha' : IsDiagramFamily Q a'} {hb' : IsDiagramFamily Q b'} {hx' : Crosses a' b'}
  {W : C(P.Surface, Circle)} {W' : C(Q.Surface, Circle)} {m : Fin P.k} {m' : Fin Q.k}
  {hW : AgreeOn Φ (circleSpan a ⊓ circleSpan b) (Bruschlinsky.cls W) (Bruschlinsky.cls W')}

/-- The morphism of a diffeomorphism depends on the complexes of the paths alone. -/
theorem sigmaHom_circleCarry_eq {Z Z₁ : MarkedSurface P.Surface} {Z' Z₁' : MarkedSurface Q.Surface}
    {r : CirclePath S ha hb hx Z} {r₁ : CirclePath S ha hb hx Z₁}
    {r' : CirclePath S' ha' hb' hx' Z'} {r₁' : CirclePath S' ha' hb' hx' Z₁'}
    {h : IsCarried Φ r r'} {h₁ : IsCarried Φ r₁ r₁'}
    {ε ε₁ : (withCircles ha hb hx).Generator → ℤˣ}
    (hε : IsCarrySign (withCircles ha hb hx) (withCircles ha' hb' hx') Φ Z Z' W W' ε)
    (hε₁ : IsCarrySign (withCircles ha hb hx) (withCircles ha' hb' hx') Φ Z₁ Z₁' W W' ε₁)
    (e : circleComplex W m r = circleComplex W m r₁)
    (e' : circleComplex W' m' r' = circleComplex W' m' r₁')
    (he : (circleComplex W m r).IsClassSign ((fun x => ε x.1) * fun x => ε₁ x.1)) :
    sigmaHom (circleCarry m m' h hW) = sigmaHom (circleCarry m m' h₁ hW) := by
  rw [circleCarry_eq hε, circleCarry_eq hε₁]
  have h₂ := hε₁.isCarriedBy h₁ m m'
  have key : ∀ {C₁ C₁' : ClassComplex} (e : circleComplex W m r = C₁)
      (e' : circleComplex W' m' r' = C₁') {ι : C₁.basis → C₁'.basis} {η : C₁.basis → ℤˣ}
      (h₂ : C₁.IsCarriedBy C₁' ι η), HEq (h.diagram.member h.mem) ι →
      HEq (fun x : (circleComplex W m r).basis => ε₁ x.1) η →
      sigmaHom (ClassComplex.hom _ (hε.isCarriedBy h m m').isMap) =
        sigmaHom (ClassComplex.hom _ h₂.isMap) := by
    rintro _ _ rfl rfl ι η h₂ hι hη
    obtain rfl := eq_of_heq hι
    obtain rfl := eq_of_heq hη
    exact congrArg sigmaHom ((hε.isCarriedBy h m m').hom_eq h₂ he)
  exact key e e' h₂ HEq.rfl HEq.rfl

variable (H : HasTranslateIsos (D := withCircles ha hb hx) W m {x | x.1 ∈ S a b})
  (hk : P.k = 1) (hS : IsDiscSetting (withCircles ha hb hx) .hat {x | x.1 ∈ S a b})
  (H' : HasTranslateIsos (D := withCircles ha' hb' hx') W' m' {x | x.1 ∈ S' a' b'})
  (hk' : Q.k = 1) (hS' : IsDiscSetting (withCircles ha' hb' hx') .hat {x | x.1 ∈ S' a' b'})
  {hd : IsCarriedDiagram (withCircles ha hb hx) (withCircles ha' hb' hx') Φ}
  {hm : ∀ x ∈ {x | x.1 ∈ S a b}, hd.generatorEquiv x ∈ {x | x.1 ∈ S' a' b'}}
  {Y : MarkedSurface Q.Surface}

/-- Regular paths. -/
theorem exists_change_comp_circleCarry {A : AnalyticData (withCircles ha hb hx)}
    {A' : AnalyticData (withCircles ha' hb' hx')}
    (hA : ∀ J, (markedData (D := withCircles ha' hb' hx') Y A').IsPath J →
      (markedData (D := withCircles ha hb hx) (markedThrough hd.surface Y) A).IsPath
        (castPath (S := Y.Carrier) hd.d_eq J)) {r' q' : CirclePath S' ha' hb' hx' Y}
    (hr : (signedTheory H' hk' hS').IsRegular A' r'.2.1)
    (hq : (signedTheory H' hk' hS').IsRegular A' q'.2.1) {h : IsCarried Φ (hd.datum hm r') r'}
    {h' : IsCarried Φ (hd.datum hm q') q'} :
    ∃ (hr₀ : (signedTheory H hk hS).IsRegular A (hd.datum hm r').2.1)
      (hq₀ : (signedTheory H hk hS).IsRegular A (hd.datum hm q').2.1),
      ((signedTheory H hk hS).change hr₀ hq₀).hom ≫ circleCarry m m' h' hW =
        circleCarry m m' h hW ≫ ((signedTheory H' hk' hS').change hr hq).hom := by
  obtain ⟨K, hK, hf', e'⟩ := isSurfaceChange_changeIso (D := withCircles ha' hb' hx') (W := W')
    (m := m') hk' hS' hr hq
  have hK₀ := isRegularJoining_castPath hd hA hK
  have hf := isMap_surfaceStrips (D := withCircles ha hb hx) hk hS W m hK₀
  refine ⟨hK₀.bot, hK₀.top, ?_⟩
  have e := H.eq_change hk hS (isSurfaceChange_changeIso (D := withCircles ha hb hx) hk hS hK₀.bot
    hK₀.top) ⟨_, hK₀, hf, rfl⟩
  have key := hom_comp_circleCarry (h := h) (h' := h') (hW := hW) (κ := Homeomorph.refl Y.Carrier)
    (fun _ => rfl) hK₀ hK (fun t => hd.intertwinesPaths (K t)) hf hf'
  exact (congrArg (fun φ => CategoryStruct.comp φ (circleCarry m m' h' hW)) e).trans
    (key.trans (congrArg (fun φ => CategoryStruct.comp (circleCarry m m' h hW) φ) e'.symm))

include H hk hS H' hk' hS' in
/-- **The isomorphisms of paths** over one marked surface are carried along. -/
theorem pathIso_comp_circleCarry {r' q' : CirclePath S' ha' hb' hx' Y}
    {h : IsCarried Φ (hd.datum hm r') r'} {h' : IsCarried Φ (hd.datum hm q') q'} :
    ((signedTheory H hk hS).pathIso (hd.datum hm r') (hd.datum hm q')).hom ≫
        circleCarry m m' h' hW =
      circleCarry m m' h hW ≫ ((signedTheory H' hk' hS').pathIso r' q').hom := by
  obtain ⟨ε, hε⟩ := h.exists_isCarrySign hW
  have hA : ∀ (A' : AnalyticData (withCircles ha' hb' hx')) J,
      (markedData (D := withCircles ha' hb' hx') Y A').IsPath J →
      (markedData (D := withCircles ha hb hx) (markedThrough hd.surface Y)
        (hd.exists_data A').choose).IsPath (castPath (S := Y.Carrier) hd.d_eq J) := fun A' =>
    (hd.exists_data A').choose_spec.1 Y
  have hcast : Continuous (castPath (S := Y.Carrier) hd.d_eq) := by
    have key : ∀ {d d' : ℕ} (e : d' = d), Continuous (castPath (S := Y.Carrier) e) := by
      rintro d _ rfl
      exact continuous_id
    exact key hd.d_eq
  have hc : ∀ r' : CirclePath S' ha' hb' hx' Y,
      IsCarried (S := S) (ha := ha) (hb := hb) (hx := hx) Φ (hd.datum hm r') r' :=
    isCarried_datum hd hm hS.closed
  -- regular paths near a path
  have near : ∀ (r' : CirclePath S' ha' hb' hx' Y), ∀ O ∈ 𝓝 r'.2.1, ∀ O₀ ∈ 𝓝 (hd.datum hm r').2.1,
      ∃ R : LowPath r'.1 3 {x | x.1 ∈ S' a' b'} Y, IsSurfaceRegular r'.1 R.1 ∧ R.1 ∈ O ∧
        (hd.datum hm ⟨r'.1, R⟩).2.1 ∈ O₀ ∧ sigmaHom (circleCarry m m' (hc ⟨r'.1, R⟩) hW) =
          sigmaHom (circleCarry m m' (hc r') hW) := by
    intro r' O hO O₀ hO₀
    have e := (eventually_surfaceComplex_eq (D := withCircles ha' hb' hx') hk' hS' (A := r'.1)
      (c := fun _ => Y) (r := fun _ => r'.2) (isContinuousCurve_const r'.2.2.1) W' m').self_of_nhds
    have e₀ := (eventually_surfaceComplex_eq (D := withCircles ha hb hx) hk hS
      (A := (hd.datum hm r').1) (c := fun _ => markedThrough hd.surface Y)
      (r := fun _ => (hd.datum hm r').2) (isContinuousCurve_const (hd.datum hm r').2.2.1) W
        m).self_of_nhds
    obtain ⟨R, ⟨⟨hRO, hRe⟩, hRO₀, hRe₀⟩, hR⟩ := (signedTheory H' hk' hS').exists_isRegular r'.2
      (inter_mem (inter_mem hO e) (hcast.continuousAt (inter_mem hO₀ e₀)))
    let R' : LowPath r'.1 3 {x | x.1 ∈ S' a' b'} Y := ⟨R, isPath_surfaceData_iff.1 hR.path,
      (isLowPath_of_isRegularPath (M := markedMulti (twoFamilies (withCircles ha' hb' hx')) Y)
        hR _).low⟩
    obtain ⟨hR₀, -⟩ := exists_change_comp_circleCarry H hk hS H' hk' hS' (hA r'.1)
      (r' := ⟨r'.1, R'⟩) (q' := ⟨r'.1, R'⟩) hR hR (hW := hW) (h := hc _) (h' := hc _)
    exact ⟨R', hR, hRO, hRO₀, sigmaHom_circleCarry_eq hε hε (hRe₀ hR₀) (hRe hR)
      (hε.isClassSign hε (hd.datum hm ⟨r'.1, R'⟩) ⟨r'.1, R'⟩ m)⟩
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_prod_iff.1
    ((signedTheory H' hk' hS').eventually_iso_eq_pathIso r' q')
  obtain ⟨U₀, hU₀, V₀, hV₀, hUV₀⟩ := mem_prod_iff.1
    ((signedTheory H hk hS).eventually_iso_eq_pathIso (hd.datum hm r') (hd.datum hm q'))
  obtain ⟨R, hR, hRU, hRU₀, hRc⟩ := near r' U hU U₀ hU₀
  obtain ⟨T, hT, hTV, hTV₀, hTc⟩ := near q' V hV V₀ hV₀
  obtain ⟨K, hK, hK', -⟩ := (signedTheory H' hk' hS').exists_common Y r'.1 q'.1 q'.1
  let C : LowPath r'.1 3 {x | x.1 ∈ S' a' b'} Y := ⟨K, isPath_surfaceData_iff.1 hK.path,
    (isLowPath_of_isRegularPath (M := markedMulti (twoFamilies (withCircles ha' hb' hx')) Y)
      hK _).low⟩
  obtain ⟨hR₀, hC₀, s₁⟩ := exists_change_comp_circleCarry H hk hS H' hk' hS' (hA r'.1)
      (r' := ⟨r'.1, R⟩) (q' := ⟨r'.1, C⟩) hR hK (hW := hW) (h := hc _) (h' := hc _)
  obtain ⟨hC₁, hT₀, s₂⟩ := exists_change_comp_circleCarry H hk hS H' hk' hS' (hA q'.1)
      (r' := ⟨r'.1, C⟩) (q' := ⟨q'.1, T⟩) hK' hT (hW := hW) (h := hc _) (h' := hc _)
  have e' := (congrArg sigmaIso ((signedTheory H' hk' hS').iso_eq hR hT hK hK')).symm.trans
    (hUV (mk_mem_prod hRU hTV) hR hT)
  have e := (congrArg sigmaIso ((signedTheory H hk hS).iso_eq hR₀ hT₀ hC₀ hC₁)).symm.trans
    (hUV₀ (mk_mem_prod hRU₀ hTV₀) hR₀ hT₀)
  refine comp_eq_comp_of_sigmaHom_eq (sigmaHom_hom_eq_of_sigmaIso_eq e) hTc hRc
    (sigmaHom_hom_eq_of_sigmaIso_eq e') ?_
  exact ((CommSq.mk s₁).horiz_comp ⟨s₂⟩).w

/-- A carried path is a copy of the same path over the surface of the other one. -/
theorem IsCarried.isCopy {Z : MarkedSurface P.Surface} {Z' : MarkedSurface Q.Surface}
    {r : CirclePath S ha hb hx Z} {r' : CirclePath S' ha' hb' hx' Z'} (h : IsCarried Φ r r') :
    IsCopy r.2.1 (h.diagram.datum h.mem r').2.1 := by
  obtain ⟨κ, hκ, hm, hi⟩ := h.path
  have key : ∀ {d : ℕ} (e : d = P.d)
      {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace Z'.Carrier d)},
      IntertwinesPaths κ r.2.1 J →
      IntertwinesPaths κ r.2.1 (castPath (S := Z'.Carrier) e J) := by
    rintro _ rfl J h
    exact h
  exact .of_intertwinesPaths (Z' := markedThrough h.diagram.surface Z') hκ hm
    (key h.diagram.d_eq hi)

/-- The identity carries every path to its copies. -/
theorem isCarried_refl_of_isCopy (hk : P.k = 1)
    (hS : IsClassClosed (withCircles ha hb hx) {x | x.1 ∈ S a b}) {Y Z : MarkedSurface P.Surface}
    {r : CirclePath S ha hb hx Y} {q : CirclePath S ha hb hx Z} (h : IsCopy r.2.1 q.2.1) :
    IsCarried (.refl _ _ _) r q where
  diagram := ⟨hk, hk, MOV.isOrientationPreservingOn_refl P, fun j j' =>
    have : Subsingleton (Fin P.k) := hk ▸ inferInstance
    congrArg P.w (Subsingleton.elim j j'), rfl, rfl⟩
  mem x hxS := by rwa [generatorEquiv_eq_self (D := withCircles ha hb hx) fun _ _ => rfl]
  isClassClosed := hS
  path := ⟨copyMap Y Z, h.holomorphic, copyMap_map, h.intertwinesPaths⟩

/-- The morphism of a diffeomorphism for a copy of the path. -/
theorem IsCarried.circleCarry_eq_of_isCopy (hk : P.k = 1) {Y Z : MarkedSurface P.Surface}
    {Z' : MarkedSurface Q.Surface} {r : CirclePath S ha hb hx Y} {q : CirclePath S ha hb hx Z}
    {r' : CirclePath S' ha' hb' hx' Z'} (h : IsCarried Φ r r') (h' : IsCarried Φ q r')
    (hc : IsCopy r.2.1 q.2.1) :
    ∃ e, circleCarry m m' h hW = eqToHom e ≫ circleCarry m m' h' hW := by
  have g := isCarried_refl_of_isCopy hk h.isClassClosed hc
  have hI : AgreeOn (.refl _ _ _) (circleSpan a ⊓ circleSpan b) (Bruschlinsky.cls W)
      (Bruschlinsky.cls W) := fun l _ =>
    congrArg (fun κ => l κ % 2) (Bruschlinsky.pullback_id _).symm
  have key := circleCarry_comp (m := m) (m' := m) (m'' := m') (h := g) (h' := h') (h'' := h)
    (hW := hI) (hW' := hW) (hW'' := hW)
  rw [g.circleCarry_eq_eqToHom (fun _ _ => rfl) fun _ _ => rfl] at key
  exact ⟨_, key.symm⟩

/-- **The isomorphisms of paths** over one marked surface are carried along. -/
theorem circlePathIso_comp_circleCarry {Z : MarkedSurface P.Surface} {Z' : MarkedSurface Q.Surface}
    {r q : CirclePath S ha hb hx Z} {r' q' : CirclePath S' ha' hb' hx' Z'} (h : IsCarried Φ r r')
    (h' : IsCarried Φ q q') {hk hS hk' hS'} :
    (circlePathIso W m hk hS r q).hom ≫ circleCarry m m' h' hW =
      circleCarry m m' h hW ≫ (circlePathIso W' m' hk' hS' r' q').hom := by
  have H := hasTranslateIsos (D := withCircles ha hb hx) W hk m hS
  have H' := hasTranslateIsos (D := withCircles ha' hb' hx') W' hk' m' hS'
  have hc := fun r' : CirclePath S' ha' hb' hx' Z' =>
    isCarried_datum h.diagram h.mem h.isClassClosed r'
  have e := H.sigmaIso_pathIso_eq_of_isCopy hk hS h.isCopy h'.isCopy
  have key := pathIso_comp_circleCarry H hk hS H' hk' hS' (hW := hW) (h := hc r') (h' := hc q')
  obtain ⟨e₁, h₁⟩ := h.circleCarry_eq_of_isCopy (m := m) (m' := m') (hW := hW) hk (hc r') h.isCopy
  obtain ⟨e₂, h₂⟩ := h'.circleCarry_eq_of_isCopy (m := m) (m' := m') (hW := hW) hk (hc q') h'.isCopy
  rw [h₁, h₂, Category.assoc]
  refine Eq.trans ?_ (congrArg (CategoryStruct.comp (eqToHom e₁)) key)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (fun φ => φ ≫ circleCarry m m' (hc q') hW)
    (eqToHom_comp_eq_of_sigmaHom_eq (sigmaHom_hom_eq_of_sigmaIso_eq e) e₁ e₂).symm).trans
      (Category.assoc _ _ _))

end RefinedNotions.SignedNaturality
