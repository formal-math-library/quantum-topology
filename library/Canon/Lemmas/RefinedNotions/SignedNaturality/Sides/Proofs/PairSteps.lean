/-
Steps between the sides of a based manifold, made from their pairs of handlebodies.
-/
import Canon.Lemmas.Manifold.FamilyInverse
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.AlongMoves
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.ModelTransport
import Canon.Lemmas.FurtherProofs.FloerNaturality.Bumps.Proofs.CoreLoops
import Canon.Lemmas.FurtherProofs.FloerNaturality.Sides.Proofs.BendBounds

/-!
# Steps made from pairs of handlebodies

The boundaries of the sides of a based manifold are based surfaces. When a theory of bends has a
pair of handlebodies for each side, natural for diffeomorphisms and bends, the objects of these
pairs are those of a functor of steps: diffeomorphisms act by their restrictions to the boundaries,
and bends by the circles that bound discs in their balls.

## Main definitions

* `RefinedNotions.SignedNaturality.SidePairs`: the pairs of the sides.
* `RefinedNotions.SignedNaturality.SidePairs.steps`: the functor of steps.

## Main results

* `RefinedNotions.SignedNaturality.SidePairs.isNatural`, `SidePairs.isLocal`: it is natural.
-/

open CategoryTheory Set Metric Canon FloerAnalysis FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality BasedSurface
open scoped Manifold ContDiff Topology

universe u v u' v'

noncomputable section

namespace RefinedNotions.SignedNaturality

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-! ### Cuts and bends under diffeomorphisms -/

/-- **A diffeomorphism carries cuts along.** -/
theorem exists_induces_cut {F F' : BasedSurface} (K : Cut F) (g : Diffeo F F') :
    ∃ (K' : Cut F') (h : Diffeo K.base K'.base), K.Induces K' g h := by
  have hr := K.curve.range_mapDiffeomorph g.toDiffeomorph
  obtain ⟨c, hc⟩ := (K.curve.mapDiffeomorph g.toDiffeomorph).exists_cutAndCap_band
    (K.cap.isAnnularBand_band.diffeomorph_comp g.toDiffeomorph)
    fun t => congrArg g.toDiffeomorph (K.cap.band_core t)
  have hw : F'.point ∉ (K.curve.mapDiffeomorph g.toDiffeomorph).range := fun h => by
    rw [hr] at h
    obtain ⟨x, hx, h⟩ := h
    exact K.notMem (g.toDiffeomorph.injective (h.trans g.map_point.symm) ▸ hx)
  have hconn : IsConnected (K.curve.mapDiffeomorph g.toDiffeomorph).rangeᶜ := by
    rw [hr]
    exact image_compl_eq (f := g.toDiffeomorph) g.toDiffeomorph.bijective ▸
      K.isConnected.image _ g.toDiffeomorph.continuous.continuousOn
  obtain ⟨h, hh⟩ := Cut.exists_induces_of_band (K := K) (K' := ⟨_, hw, hconn, c⟩) g (σ := 1)
    (τ := 1) (.inl rfl) (.inl rfl) one_pos fun q _ => by
      rw [one_mul, one_mul]
      exact (congrFun hc q).symm
  exact ⟨_, h, hh⟩

section Theory

variable {D : Type u'} [Category.{v'} D] (B : BendTheory D)

/-- The isomorphism of the inverse of a diffeomorphism. -/
theorem map_symm {F F' : BasedSurface} (g : Diffeo F F') {P : B.Pair F} {P' : B.Pair F'}
    (h : B.move g P = P') : (B.map g h).symm = B.map g.symm (B.move_symm_eq h) := by
  have h1 : B.move (g.trans g.symm) P = P := by rw [B.move_trans, h, B.move_symm_eq h]
  have h2 := (B.map_trans g g.symm h (B.move_symm_eq h) h1).trans
    (B.map_of_isTrivial _ (Diffeo.isTrivial_of_apply_eq _ g.toDiffeomorph.symm_apply_apply) h1)
  rw [← Iso.trans_refl (B.map g h).symm, ← h2, ← Iso.trans_assoc, Iso.symm_self_id, Iso.refl_trans]

/-- **Diffeomorphisms carry bends to bends.** -/
theorem map_bend_map_symm {F F' G G' : BasedSurface} {K : Cut G} {e : K.Dual} {h : Diffeo F K.base}
    {K' : Cut G'} {e' : K'.Dual} {k : Diffeo K.base K'.base} {f : Diffeo F' F} {g : Diffeo G' G}
    (hK : K.Induces K' g.symm k) (he : g.symm '' e.curve.range = e'.curve.range) {P : B.Pair F}
    {P' : B.Pair F'} {Q : B.Pair G} {Q' : B.Pair G'} (hf : B.move f P' = P) (hg : B.move g Q' = Q)
    (hP : B.bend K e (B.move h P) = Q) :
    ∃ hP' : B.bend K' e' (B.move (f.trans (h.trans k)) P') = Q',
      B.map f hf ≪≫ (B.map h rfl ≪≫ B.bendIso K e (B.move h P) ≪≫
        eqToIso (congrArg B.obj hP)) ≪≫ (B.map g hg).symm =
          B.map (f.trans (h.trans k)) rfl ≪≫ B.bendIso K' e' (B.move (f.trans (h.trans k)) P') ≪≫
            eqToIso (congrArg B.obj hP') := by
  subst hf hP
  have h1 : B.move k (B.move h (B.move f P')) = B.move (f.trans (h.trans k)) P' := by
    rw [B.move_trans, B.move_trans]
  have h2 : B.bend K' e' (B.move (f.trans (h.trans k)) P') = Q' := by
    rw [← B.move_symm_eq hg, B.move_bend hK he, h1]
  subst h2
  refine ⟨rfl, ?_⟩
  rw [map_symm B g hg, eqToIso_refl, eqToIso_refl, Iso.trans_refl, Iso.trans_refl, Iso.trans_assoc,
    B.bendIso_map hK he h1, ← Iso.trans_assoc, ← Iso.trans_assoc,
    B.map_trans f h rfl rfl (B.move_trans _ _ _)]
  congr 1
  exact (B.map_trans (f.trans h) k _ h1 ((B.move_trans _ _ _).trans
    ((congrArg (B.move k) (B.move_trans _ _ _)).trans h1)))

end Theory

/-! ### The pairs of the sides -/

variable {X : BasedThreeManifold} {C : Type u} [Category.{v} C] {S : SideFunctor X C}
  {T : BendTheory C} {D : Type u'} [Category.{v'} D] {R : SideReading S T} {U V W : BasedSide X}
  {d e : BasedDiffeomorphism X X} {ψ : OpenPartialHomeomorph X.carrier E3}

/-- The circles `K` and `e` on the boundary of the side `V` lie in the ball of the chart `ψ`, where
they bound discs in the side and outside it, and off the ball `h` is the identity of the boundaries
of `U` and `V`. -/
structure IsHandleIn (R : SideReading S T) (ψ : OpenPartialHomeomorph X.carrier E3)
    (U V : BasedSide X) (K : Cut (R.surface V)) (e : K.Dual) (h : Diffeo (R.surface U) K.base) :
    Prop where
  lower : BoundsIn (R.incl V) K.curve (closure V.carrier ∩ ψ.symm '' closedBall 0 128)
  upper : BoundsIn (R.incl V) e.curve (V.carrierᶜ ∩ ψ.symm '' closedBall 0 128)
  apply_eq (x : R.surface U) (y : R.surface V) : R.incl U x = R.incl V y →
    R.incl U x ∉ ψ.symm '' closedBall 0 128 → h x = K.cap.toFun y

/-- A diffeomorphism of the manifold has one restriction to the boundaries of the sides. -/
theorem restrict_unique {g g' : Diffeo (R.surface U) (R.surface V)}
    (hg : ∀ x, R.incl V (g x) = d (R.incl U x)) (hg' : ∀ x, R.incl V (g' x) = d (R.incl U x)) :
    g = g' :=
  Diffeo.ext fun x => (R.isSmoothEmbedding V).isEmbedding.injective ((hg x).trans (hg' x).symm)

/-- **Restriction of isotopies.** A diffeomorphism that is joined to the identity by diffeomorphisms
that keep a side has a trivial restriction to its boundary. -/
theorem isTrivial_of_keep {Ψ : ℝ → BasedDiffeomorphism X X}
    (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × X.carrier => Ψ q.1 q.2)
    (h0 : ∀ x, Ψ 0 x = x) (hU : ∀ t, (Ψ t).toDiffeomorph '' U.carrier = U.carrier)
    {g : Diffeo (R.surface U) (R.surface U)} (hg : ∀ x, R.incl U (g x) = Ψ 1 (R.incl U x)) :
    g.IsTrivial := by
  choose G hG using fun t => R.exists_diffeo (Ψ t) (hU t)
  obtain rfl := restrict_unique (hG 1) hg
  have hi := R.isSmoothEmbedding U
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun p : ℝ × R.surface U => G p.1 p.2 :=
    MOV.contMDiff_of_smoothEmbedding_comp hi <| by
      rw [show R.incl U ∘ (fun p : ℝ × R.surface U => G p.1 p.2) =
        (fun q : ℝ × X.carrier => Ψ q.1 q.2) ∘ fun p : ℝ × R.surface U => (p.1, R.incl U p.2) from
          funext fun p => hG p.1 p.2]
      exact hΨ.comp (contMDiff_fst.prodMk (hi.contMDiff.comp contMDiff_snd))
  exact ⟨fun p => G p.1 p.2, fun p => (G p.1).toDiffeomorph.symm p.2, h1,
    fun p => Manifold.contMDiffAt_symm_family (θ := fun t => (G t).toDiffeomorph) h1
      BoundarylessManifold.isInteriorPoint,
    fun t x => (G t).toDiffeomorph.symm_apply_apply x,
    fun t x => (G t).toDiffeomorph.apply_symm_apply x, fun t x hx => hx ▸ (G t).map_point,
    fun x => hi.isEmbedding.injective ((hG 0 x).trans (h0 _)), fun _ => rfl⟩

/-- A disc is carried along by diffeomorphisms. -/
theorem boundsIn_carry {V' : BasedSide X} {g : Diffeo (R.surface V') (R.surface V)}
    (hg : ∀ x, R.incl V (g x) = d (R.incl V' x))
    {γ : SimpleClosedCurve (𝓡 2) (R.surface V)} {γ' : SimpleClosedCurve (𝓡 2) (R.surface V')}
    (hγ : g.symm '' γ.range = γ'.range) {A A' : Set X.carrier} (h : BoundsIn (R.incl V) γ A)
    (hA : ∀ x ∈ A, d.inv x ∈ A') : BoundsIn (R.incl V') γ' A' := by
  obtain ⟨Δ, hΔ, hΔA, hΔγ⟩ := h
  have h1 : BoundsIn (R.incl V') (γ.mapDiffeomorph g.symm.toDiffeomorph) A' :=
    ⟨d.inv ∘ Δ, d.inv.toDiffeomorph.contMDiff.continuous.comp_continuousOn hΔ,
      fun z hz => hA _ (hΔA hz), fun t => by
        rw [Function.comp_apply, hΔγ]
        have h2 := hg (g.symm (γ t))
        rw [show g (g.symm (γ t)) = γ t from g.toDiffeomorph.apply_symm_apply _] at h2
        rw [h2]
        exact d.inv_apply_apply _⟩
  exact h1.of_range_eq (hγ.symm.trans (γ.range_mapDiffeomorph g.symm.toDiffeomorph).symm)

/-- The circles of a bend are carried along by diffeomorphisms. -/
theorem IsHandleIn.carry {U' V' : BasedSide X} {K : Cut (R.surface V)} {e : K.Dual}
    {h : Diffeo (R.surface U) K.base} (hK : IsHandleIn R ψ U V K e h)
    (hV : d.toDiffeomorph '' V'.carrier = V.carrier)
    {f : Diffeo (R.surface U') (R.surface U)} {g : Diffeo (R.surface V') (R.surface V)}
    (hf : ∀ x, R.incl U (f x) = d (R.incl U' x)) (hg : ∀ x, R.incl V (g x) = d (R.incl V' x))
    {K' : Cut (R.surface V')} {e' : K'.Dual} {k : Diffeo K.base K'.base}
    (hk : K.Induces K' g.symm k) (he : g.symm '' e.curve.range = e'.curve.range) :
    IsHandleIn R (d.toDiffeomorph.toHomeomorph.transOpenPartialHomeomorph ψ) U' V' K' e'
      (f.trans (h.trans k)) := by
  have hball : (d.toDiffeomorph.toHomeomorph.transOpenPartialHomeomorph ψ).symm ''
      closedBall 0 128 = d.inv.toDiffeomorph '' (ψ.symm '' closedBall 0 128) :=
    image_comp d.inv.toDiffeomorph ψ.symm _
  have hV' : d.inv.toDiffeomorph '' V.carrier = V'.carrier := by
    rw [← hV, image_image]
    exact (image_congr fun x _ => d.inv_apply_apply x).trans (image_id _)
  have hlow := boundsIn_carry hg hk.image_curve hK.lower
    (A' := closure V'.carrier ∩ d.inv.toDiffeomorph '' (ψ.symm '' closedBall 0 128)) fun x hx =>
      ⟨map_mem_closure d.inv.toDiffeomorph.contMDiff.continuous hx.1 fun y hy =>
        hV' ▸ mem_image_of_mem _ hy, mem_image_of_mem _ hx.2⟩
  refine ⟨hball ▸ hlow, hball ▸ boundsIn_carry hg he hK.upper fun x hx =>
    ⟨fun h1 => hx.1 (hV ▸ ⟨_, h1, d.apply_inv_apply x⟩), mem_image_of_mem _ hx.2⟩,
    fun x y hxy hx => ?_⟩
  rw [hball] at hx
  have h1 : R.incl U (f x) = R.incl V (g y) := (hf x).trans ((congrArg d hxy).trans (hg y).symm)
  have h2 : R.incl U (f x) ∉ ψ.symm '' closedBall 0 128 := fun h2 =>
    hx ⟨_, h2, (congrArg d.inv (hf x)).trans (d.inv_apply_apply _)⟩
  have hy : g y ∉ K.curve.range := by
    rintro ⟨t, ht⟩
    obtain ⟨Δ, -, hΔ, hΔK⟩ := hK.lower
    refine h2 (h1 ▸ ht ▸ hΔK t ▸ (hΔ ?_).2)
    exact mem_closedBall_zero_iff.2 (Circle.norm_coe _).le
  have h3 : g.symm (g y) = y := g.toDiffeomorph.symm_apply_apply y
  exact (congrArg k (hK.apply_eq _ _ h1 h2)).trans ((hk.apply_toFun _ hy).trans
    (congrArg K'.cap.toFun h3))

/-- Pairs of handlebodies for the sides of a based manifold, with the handlebodies of a given
reading of the sides, which are natural for diffeomorphisms and for bends. -/
structure SidePairs (R : SideReading S T) (B : BendTheory D) where
  /-- The pair of a side. -/
  pair (V : BasedSide X) : B.Pair (R.surface V)
  lower_pair (V : BasedSide X) : B.lower (pair V) = T.lower (R.pair V)
  upper_pair (V : BasedSide X) : B.upper (pair V) = T.upper (R.pair V)
  move_pair {U V : BasedSide X} (d : BasedDiffeomorphism X X) (hd : d.IsIsotopicToId)
    (h : d.toDiffeomorph '' U.carrier = V.carrier) (g : Diffeo (R.surface U) (R.surface V))
    (hg : ∀ x, R.incl V (g x) = d (R.incl U x)) : B.move g (pair U) = pair V
  exists_bend {U V : BasedSide X} {ψ : OpenPartialHomeomorph X.carrier E3}
    (hψ : IsBendIn ψ U.carrier V.carrier) (hw : X.basepoint ∉ ψ.source) :
    ∃ (K : Cut (R.surface V)) (e : K.Dual) (h : Diffeo (R.surface U) K.base),
      IsHandleIn R ψ U V K e h ∧ B.bend K e (B.move h (pair U)) = pair V

namespace SidePairs

variable {B : BendTheory D} (P : SidePairs R B)

/-- The isomorphism of a diffeomorphism of the manifold is that of its restriction. -/
def carry (d : BasedDiffeomorphism X X) (hd : d.IsIsotopicToId)
    (h : d.toDiffeomorph '' U.carrier = V.carrier) : B.obj (P.pair U) ≅ B.obj (P.pair V) :=
  B.map (R.exists_diffeo d h).choose (P.move_pair d hd h _ (R.exists_diffeo d h).choose_spec)

/-- The isomorphism of the restriction. -/
theorem carry_eq (hd : d.IsIsotopicToId) (h : d.toDiffeomorph '' U.carrier = V.carrier)
    {g : Diffeo (R.surface U) (R.surface V)} (hg : ∀ x, R.incl V (g x) = d (R.incl U x)) :
    P.carry d hd h = B.map g (P.move_pair d hd h g hg) := by
  obtain rfl := restrict_unique (R.exists_diffeo d h).choose_spec hg
  rfl

/-- **The functor of steps** made from the pairs of the sides. -/
def steps : SideFunctor X D where
  obj V := B.obj (P.pair V)
  carry := P.carry
  carry_trans {U V W} d e f hd he hf hU hV h hW := by
    obtain ⟨g, hg⟩ := R.exists_diffeo d hU
    obtain ⟨g', hg'⟩ := R.exists_diffeo e hV
    rw [P.carry_eq hd hU hg, P.carry_eq he hV hg', P.carry_eq hf hW (g := g.trans g') fun x => by
      rw [h, ← hg]
      exact hg' (g x)]
    exact B.map_trans g g' _ _ _
  IsBend {U V} ψ φ := ∃ (K : Cut (R.surface V)) (e : K.Dual) (h : Diffeo (R.surface U) K.base)
    (hP : B.bend K e (B.move h (P.pair U)) = P.pair V), IsHandleIn R ψ U V K e h ∧
      φ = B.map h rfl ≪≫ B.bendIso K e (B.move h (P.pair U)) ≪≫ eqToIso (congrArg B.obj hP)
  exists_isBend hψ hw :=
    let ⟨K, e, h, hK, hP⟩ := P.exists_bend hψ hw
    ⟨_, K, e, h, hP, hK, rfl⟩

/-- The functor of steps, read in the theory of its pairs. -/
def reading : SideReading P.steps B where
  surface := R.surface
  incl := R.incl
  isSmoothEmbedding := R.isSmoothEmbedding
  range_incl := R.range_incl
  incl_point := R.incl_point
  pair := P.pair
  lower_pair V h := (P.lower_pair V).trans (R.lower_pair V h)
  upper_pair V h := (P.upper_pair V).trans (R.upper_pair V h)
  hom V := 𝟙 (B.obj (P.pair V))
  mono_hom V := inferInstanceAs (Mono (𝟙 (B.obj (P.pair V))))
  exists_diffeo := R.exists_diffeo
  move_pair := P.move_pair
  carry_hom {U V} d hd h g hg := by
    have e : (P.steps.carry d hd h).hom = (B.map g (P.move_pair d hd h g hg)).hom :=
      congrArg Iso.hom (P.carry_eq hd h hg)
    exact (Category.comp_id _).trans (e.trans (Category.id_comp _).symm)
  exists_bend {U V ψ φ} hψ hw hφ := by
    obtain ⟨K, e, h, hP, hK, rfl⟩ := hφ
    exact ⟨K, e, h, hP, hK.lower, hK.upper, hK.apply_eq,
      (Category.comp_id _).trans (Category.id_comp _).symm⟩

/-- Diffeomorphisms at rest near the boundary of a side act trivially. -/
theorem isLocal : P.steps.IsLocal where
  carry_of_germ d hd U h hU := by
    obtain ⟨g, hg⟩ := R.exists_diffeo d h
    refine (P.carry_eq hd h hg).trans (B.map_of_isTrivial g (g.isTrivial_of_apply_eq fun x =>
      (R.isSmoothEmbedding U).isEmbedding.injective ((hg x).trans ?_)) _)
    exact (hU _ (R.range_incl U ▸ mem_range_self x)).self_of_nhds

/-- **The functor of steps is natural.** -/
theorem isNatural : P.steps.IsNatural where
  carry_of_keep hΨ h0 hU hd := by
    obtain ⟨g, hg⟩ := R.exists_diffeo _ (hU 1)
    exact (P.carry_eq hd (hU 1) hg).trans (B.map_of_isTrivial g (isTrivial_of_keep hΨ h0 hU hg) _)
  isBend_restr _ _ hφ _ _ _ := by
    obtain ⟨K, e, h, hP, hK, hφ⟩ := hφ
    exact ⟨K, e, h, hP, ⟨hK.lower, hK.upper, hK.apply_eq⟩, hφ⟩
  isBend_carry _ _ hφ d hd hU hV := by
    obtain ⟨K, e, h, hP, hK, rfl⟩ := hφ
    obtain ⟨f, hf⟩ := R.exists_diffeo d hU
    obtain ⟨g, hg⟩ := R.exists_diffeo d hV
    obtain ⟨K', k, hk⟩ := exists_induces_cut K g.symm
    obtain ⟨e', he⟩ := hk.exists_dual e
    obtain ⟨hP', h1⟩ := map_bend_map_symm B hk he (P.move_pair d hd hU f hf)
      (P.move_pair d hd hV g hg) hP
    refine ⟨K', e', f.trans (h.trans k), hP', hK.carry hV hf hg hk he, Eq.trans ?_ h1⟩
    rw [← P.carry_eq hd hU hf, ← P.carry_eq hd hV hg]
    rfl

end SidePairs

end RefinedNotions.SignedNaturality
