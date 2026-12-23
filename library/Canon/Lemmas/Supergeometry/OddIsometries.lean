import Canon.Lemmas.Supergeometry.OddCharts
import Canon.Lemmas.Supergeometry.OddGluing
import Canon.Lemmas.Supergeometry.OddPathGlobal

/-!
# Isometries of families of odd lines

## Main definitions

* `Supermanifold.OddFamily.lineIsometry f g`: the isometry of odd lines given by a point `g` of the
  isometry group of `ℝ^{0|1}`; all are of this form, by `exists_eq_lineIsometry`.

## Main results

* `Supermanifold.OddFamily.exists_isometry`: a chart of a family gives isometries from odd lines.
* `Supermanifold.OddFamily.Isometry.existsUnique_comp_eq`: isometries from odd lines to the same
  member of a family differ by exactly one isometry of the odd line.
-/

open TopologicalSpace Set Topology

noncomputable section

universe u

namespace SuperCommAlgebra

variable {A : SuperCommAlgebra.{u}}

/-- The image of the odd coordinate under an isometry. -/
theorem OddIsometry.inclOdd_add_inclOdd_mul_theta (g : OddIsometry A) :
    A.inclOdd g.translation + A.inclOdd g.sign * A.theta =
      ThetaPair.mk g.translation g.sign := by
  refine ThetaPair.ext ?_ ?_
  · change g.translation + g.sign * 0 = g.translation
    rw [mul_zero, add_zero]
  · change (0 : A) + (0 * 0 + A.parity g.sign * 1) = g.sign
    rw [g.parity_sign, zero_mul, zero_add, zero_add, mul_one]

/-- The reflection `θ ↦ -θ` of the odd line. -/
def OddIsometry.reflection (A : SuperCommAlgebra.{u}) : OddIsometry A :=
  .ofParts (-1) 0 (by rw [map_neg, map_one]) (by rw [neg_mul_neg, one_mul]) (by simp)

end SuperCommAlgebra

namespace Supermanifold

open SuperCommAlgebra (ThetaPair OddIsometry)

variable {R R' S T T' : Supermanifold.{u}}

namespace OddFamily

/-- The coordinates that are isometric to the standard one of the odd line. -/
theorem isometricAt_line_iff {d : OddChart (oddLine T)} {y : T.space} :
    OddChart.IsometricAt (oddLineProj T) ⟨⊤, oddTheta ⊤, oddTheta_mem ⊤⟩ d y ↔
      ∃ (W : Opens T.space) (h : W ≤ d.domain) (g : OddIsometry (T.functions W)), y ∈ W ∧
        (oddLine T).restrict h d.coord = ThetaPair.mk g.translation g.sign := by
  have key {V W : Opens T.space} (h : W ≤ V) (g : OddIsometry (T.functions V)) :
      (oddLine T).restrict h ((oddLineProj T).pullback V g.translation) +
        (oddLine T).restrict h ((oddLineProj T).pullback V g.sign) *
          (oddLine T).restrict le_top (oddTheta ⊤) =
      ThetaPair.mk (g.map (T.restrict h)).translation (g.map (T.restrict h)).sign := by
    refine Eq.trans ?_ (OddIsometry.inclOdd_add_inclOdd_mul_theta _)
    exact congrArg₂ (· + ·) (SuperCommAlgebra.adjoinOdd_inclOdd _ _) (congrArg₂ (· * ·)
      (SuperCommAlgebra.adjoinOdd_inclOdd _ _) (SuperCommAlgebra.adjoinOdd_theta _))
  constructor
  · rintro ⟨V, g, W, _, h, hV, hy, e⟩
    exact ⟨W, h, g.map (T.restrict hV), hy, e.trans (key hV g)⟩
  · rintro ⟨W, h, g, hy, e⟩
    refine ⟨W, g, W, le_top, h, le_rfl, hy, e.trans ((congrArg (fun g : OddIsometry _ =>
      ThetaPair.mk g.translation g.sign) (OddIsometry.ext ?_ ?_)).trans (key le_rfl g).symm)⟩
    exacts [(T.restrict_refl _ _).symm, (T.restrict_refl _ _).symm]

/-- The isometry `(t, θ) ↦ (f t, s θ + τ)` of odd lines, for `g = (τ, s)`. -/
def lineIsometry (f : Hom T' T) (g : OddIsometry (T'.functions ⊤)) :
    Isometry f (line T') (line T) where
  map := oddLineMap f g
  proj_comp := oddLineProj_comp_map f g
  isometricAt := by
    rintro _ rfl _ rfl y - -
    exact isometricAt_line_iff.2 ⟨⊤, le_top, g, trivial, oddLineMap_onGlobal f g⟩

theorem lineIsometry_comp (f : Hom T S) (g : OddIsometry (T.functions ⊤)) (f' : Hom T' T)
    (g' : OddIsometry (T'.functions ⊤)) : (lineIsometry f g).comp (lineIsometry f' g') =
      lineIsometry (f.comp f') (g.map f'.onGlobal * g') :=
  Isometry.ext (oddLineMap_comp f g f' g')

/-- Isometries of odd lines over a map of parameters are points of the group of isometries. -/
theorem exists_eq_lineIsometry {f : Hom T' T} (e : Isometry f (line T') (line T)) :
    ∃ g, e = lineIsometry f g := by
  let x : (oddLine T').functions ⊤ := e.map.onGlobal (oddTheta ⊤)
  have hx : ((oddLine T').functions ⊤).parity x = -x :=
    (e.map.onGlobal.map_parity _).symm.trans ((congrArg _ (oddTheta_mem ⊤)).trans
      (map_neg e.map.onGlobal.toAlgHom _))
  have h₁ : (T'.functions ⊤).parity (ThetaPair.const x) = -ThetaPair.const x :=
    congrArg ThetaPair.const hx
  have h₂ : (T'.functions ⊤).parity (ThetaPair.coeff x) = ThetaPair.coeff x :=
    neg_injective (congrArg ThetaPair.coeff hx)
  have h₃ : ThetaPair.coeff x * ThetaPair.coeff x = 1 := eq_of_locally_eq fun t _ => by
    obtain ⟨W, h, g, ht, eg⟩ := isometricAt_line_iff.1 (e.isometricAt _ rfl _ rfl t trivial trivial)
    refine ⟨W, le_top, ht, ?_⟩
    have eg' : T'.restrict le_top (ThetaPair.coeff x) = g.sign :=
      congrArg ThetaPair.coeff (((oddLine T').restrict_restrict _ _ _).trans eg)
    refine (map_mul (T'.restrict _).toAlgHom _ _).trans (Eq.trans ?_
      (map_one (T'.restrict _).toAlgHom).symm)
    exact (congrArg₂ (· * ·) eg' eg').trans g.sign_mul_sign
  refine ⟨.ofParts (ThetaPair.coeff x) (ThetaPair.const x) h₂ h₃ h₁, Isometry.ext
    (oddLine_hom_ext (e.proj_comp.trans (oddLineProj_comp_map _ _).symm) ?_)⟩
  exact Eq.symm (oddLineMap_onGlobal _ _)

section Charts

variable {M : Supermanifold.{u}} {c : OddChart M} {p : Hom M S} {ψ ψ' : Hom (oddLine R) M}
  {g : OddIsometry (R.functions ⊤)}

/-- In the chart `c` the morphism `ψ` from an odd line is the isometry `g`. -/
def HasCoordinate (c : OddChart M) (ψ : Hom (oddLine R) M) (g : OddIsometry (R.functions ⊤)) :
    Prop :=
  ∃ h : ⊤ ≤ (c.pullback ψ).domain,
    (oddLine R).restrict h (c.pullback ψ).coord = ThetaPair.mk g.translation g.sign

theorem HasCoordinate.comp (h : HasCoordinate c ψ g) (f : Hom R' R)
    (g' : OddIsometry (R'.functions ⊤)) :
    HasCoordinate c (ψ.comp (oddLineMap f g')) (g.map f.onGlobal * g') := by
  obtain ⟨h, e⟩ := h
  refine ⟨fun t _ => h trivial, ?_⟩
  let μ := oddLineMap f g'
  have e₁ := congrArg μ.onGlobal (e.trans (oddLineMap_onGlobal (.id R) g).symm)
  have e₂ := congrArg (fun k : Hom (oddLine R') (oddLine R) => k.onGlobal (oddTheta ⊤))
    (oddLineMap_comp (.id R) g f g')
  refine Eq.trans ?_ (e₁.trans ((Hom.onGlobal_comp_apply _ _ _).symm.trans
    (e₂.trans (oddLineMap_onGlobal _ _))))
  exact Eq.symm ((congrArg ((oddLine R').restrict _) (μ.pullback_restrict _ _)).trans
    ((oddLine R').restrict_restrict _ _ _))

theorem HasCoordinate.unique {g' : OddIsometry (R.functions ⊤)} (h : HasCoordinate c ψ g)
    (h' : HasCoordinate c ψ g') : g = g' := by
  obtain ⟨_, e⟩ := h
  have e' := e.symm.trans h'.2
  exact OddIsometry.ext (congrArg ThetaPair.coeff e') (congrArg ThetaPair.const e')

/-- Morphisms from an odd line with the same coordinate are equal. -/
theorem HasCoordinate.hom_ext (hc : c.IsOpenEmbedding p) (h : HasCoordinate c ψ g)
    (h' : HasCoordinate c ψ' g) (e : p.comp ψ = p.comp ψ') : ψ = ψ' := by
  have hg : ThetaPair.mk g.translation g.sign ∈ ((oddLine R).functions ⊤).oddPart :=
    ThetaPair.ext g.parity_translation (congrArg Neg.neg g.parity_sign)
  have key {χ : Hom (oddLine R) M} (h : HasCoordinate c χ g) : (c.pullback χ).coord =
      (oddLine R).restrict le_top (ThetaPair.mk g.translation g.sign) := by
    obtain ⟨h, e⟩ := h
    exact ((oddLine R).restrict_refl _ _).symm.trans
      (((oddLine R).restrict_restrict _ _ _).symm.trans (congrArg _ e))
  obtain ⟨h₀, -⟩ := id h'
  exact (hc.2 (oddLine R) (p.comp ψ') ⟨_, hg⟩ fun t => ⟨_, h₀ (x := t) trivial, rfl⟩).unique
    ⟨fun t => h.1 (x := t) trivial, e, key h⟩ ⟨fun t => h₀ (x := t) trivial, rfl, key h'⟩

variable {Y : OddFamily S}

/-- A chart gives an isometry from the odd line over each map to the image of its domain. -/
theorem exists_isometry {c : OddChart Y.total} (hc : c ∈ Y.atlas) (f : Hom T S)
    (hf : ∀ t, f.toContinuousMap t ∈ Y.proj.toContinuousMap '' c.domain) :
    ∃ e : Isometry f (line T) Y, HasCoordinate c e.map 1 := by
  obtain ⟨ψ, ⟨h, hp, e⟩, -⟩ := (Y.isOpenEmbedding c hc).2 (oddLine T) (f.comp (oddLineProj T))
    ⟨oddTheta ⊤, oddTheta_mem ⊤⟩ hf
  have h' : HasCoordinate c ψ 1 := ⟨fun t _ => h t, (congrArg _ e).trans
    (((oddLine T).restrict_restrict _ _ _).trans ((oddLine T).restrict_refl _ _))⟩
  refine ⟨⟨ψ, hp, ?_⟩, h'⟩
  rintro _ rfl c' hc' t - ht
  exact (isometricAt_line_iff.2 ⟨⊤, h'.1, 1, trivial, h'.2⟩).trans
    ((Y.isometricAt c hc c' hc' _ (h t) ht).map hp)

/-- Near each point an isometry from an odd line is given in a chart by an isometry. -/
theorem Isometry.exists_hasCoordinate {c : OddChart Y.total} (hc : c ∈ Y.atlas) {f : Hom T S}
    (e : Isometry f (line T) Y) {t : T.space} (ht : e.map.toContinuousMap t ∈ c.domain) :
    ∃ W : Opens T.space, t ∈ W ∧ ∃ g : OddIsometry ((T.sub W).functions ⊤),
      HasCoordinate c (e.map.comp (oddLineMap (T.incl W) 1)) g := by
  obtain ⟨W, h, g, htW, eg⟩ := isometricAt_line_iff.1 (e.isometricAt _ rfl c hc t trivial ht)
  have hW : subImage (⊤ : Opens W) ≤ W := by
    rintro _ ⟨x, -, rfl⟩
    exact x.2
  refine ⟨W, htW, g.map (T.restrict hW), fun x _ => h x.2, ?_⟩
  have k := oddLineMap_one_pullback (T.incl W) _ (c.pullback e.map).coord
  refine (congrArg ((oddLine (T.sub W)).restrict _) k).trans ?_
  refine Eq.trans ?_ (congrArg (T.restrict hW).adjoinOdd eg)
  exact ThetaPair.ext ((T.restrict_restrict _ _ _).trans (T.restrict_restrict _ _ _).symm)
    ((T.restrict_restrict _ _ _).trans (T.restrict_restrict _ _ _).symm)

theorem HasCoordinate.comp_of_eq {ψ : Hom (oddLine T) M} {i : Hom R T}
    (h : HasCoordinate c (ψ.comp (oddLineMap i 1)) g) {j : Hom R' R} {k : Hom R' T}
    (hk : i.comp j = k) (g' : OddIsometry (R'.functions ⊤)) :
    HasCoordinate c (ψ.comp (oddLineMap k g')) (g.map j.onGlobal * g') := by
  have e : (oddLineMap i 1).comp (oddLineMap j g') = oddLineMap k g' := by
    rw [oddLineMap_comp, OddIsometry.map_identity, one_mul, hk]
  have := h.comp j g'
  rwa [Hom.comp_assoc, e] at this

theorem Isometry.proj_comp_oddLineMap {f : Hom T S} (e : Isometry f (line T) Y) (k : Hom R T)
    (g : OddIsometry (R.functions ⊤)) :
    Y.proj.comp (e.map.comp (oddLineMap k g)) = (f.comp k).comp (oddLineProj R) :=
  (congrArg (Hom.comp · (oddLineMap k g)) e.proj_comp).trans
    (congrArg f.comp (oddLineProj_comp_map k g))

/-- Isometries from odd lines to the same member of a family differ near each point by an isometry
of the odd lines. -/
theorem Isometry.exists_comp_eq {f : Hom T S} {f' : Hom T' S} (e : Isometry f (line T) Y)
    (e' : Isometry f' (line T') Y) {r : Hom T' T} (hr : f' = f.comp r) {t : T'.space}
    (ht : e'.map.toContinuousMap t = e.map.toContinuousMap (r.toContinuousMap t)) :
    ∃ W : Opens T'.space, t ∈ W ∧ ∀ W' ≤ W, ∃ g : OddIsometry ((T'.sub W').functions ⊤),
      e'.map.comp (oddLineMap (T'.incl W') 1) =
        e.map.comp (oddLineMap (r.comp (T'.incl W')) g) := by
  obtain ⟨c, hc, hy⟩ := Y.exists_chart (e.map.toContinuousMap (r.toContinuousMap t))
  obtain ⟨W₁, h₁, g₁, H₁⟩ := e.exists_hasCoordinate hc hy
  obtain ⟨W₂, h₂, g₂, H₂⟩ := e'.exists_hasCoordinate hc (ht ▸ hy)
  refine ⟨W₂ ⊓ Opens.comap r.toContinuousMap W₁, ⟨h₂, h₁⟩, fun W' hW' => ?_⟩
  let j : Hom (T'.sub W') (T'.sub W₂) := T'.inclusion fun _ hx => (hW' hx).1
  let i : Hom (T'.sub W') (T.sub W₁) := (r.comp (T'.incl W')).lift fun x => (hW' x.2).2
  have H₁' := H₁.comp_of_eq (j := i) (incl_comp_lift _ _)
    ((g₁.map i.onGlobal)⁻¹ * (g₂.map j.onGlobal * 1))
  rw [mul_inv_cancel_left] at H₁'
  refine ⟨_, (H₂.comp_of_eq (j := j) (incl_comp_inclusion _) 1).hom_ext (Y.isOpenEmbedding c hc)
    H₁' ((e'.proj_comp_oddLineMap _ _).trans (Eq.trans ?_ (e.proj_comp_oddLineMap _ _).symm))⟩
  subst hr
  rfl

end Charts

variable {Y : OddFamily S}

/-- An isometry from an odd line is injective on the isometries to this line. -/
theorem Isometry.cancel {f : Hom T S} (e : Isometry f (line T) Y) {r : Hom T' T}
    {g g' : OddIsometry (T'.functions ⊤)}
    (h : e.map.comp (oddLineMap r g) = e.map.comp (oddLineMap r g')) : g = g' := by
  have key (t : T'.space) : ∃ V : Opens T'.space, t ∈ V ∧
      g.map (T'.incl V).onGlobal = g'.map (T'.incl V).onGlobal := by
    obtain ⟨c, hc, hy⟩ := Y.exists_chart (e.map.toContinuousMap (r.toContinuousMap t))
    obtain ⟨W, ht, g₁, H⟩ := e.exists_hasCoordinate hc hy
    let O := Opens.comap r.toContinuousMap W
    let i : Hom (T'.sub O) (T.sub W) := (r.comp (T'.incl O)).lift fun x => x.2
    refine ⟨O, ht, ?_⟩
    have k (g : OddIsometry (T'.functions ⊤)) :
        HasCoordinate c ((e.map.comp (oddLineMap r g)).comp (oddLineMap (T'.incl O) 1))
          (g₁.map i.onGlobal * g.map (T'.incl O).onGlobal) := by
      have := H.comp_of_eq (j := i) (incl_comp_lift _ _) (g.map (T'.incl O).onGlobal)
      rwa [← mul_one (g.map (T'.incl O).onGlobal), ← oddLineMap_comp r g, mul_one] at this
    have h' := k g
    rw [h] at h'
    exact mul_left_cancel (h'.unique (k g'))
  refine OddIsometry.ext (eq_of_onGlobal_incl fun t => ?_) (eq_of_onGlobal_incl fun t => ?_)
  · obtain ⟨V, ht, h⟩ := key t
    exact ⟨V, ht, congrArg OddIsometry.sign h⟩
  · obtain ⟨V, ht, h⟩ := key t
    exact ⟨V, ht, congrArg OddIsometry.translation h⟩

/-- Isometries from odd lines to the same member of a family differ by exactly one isometry. -/
theorem Isometry.existsUnique_comp_eq {f : Hom T S} {f' : Hom T' S} (e : Isometry f (line T) Y)
    (e' : Isometry f' (line T') Y) {r : Hom T' T} (hr : f' = f.comp r)
    (ht : ∀ t : T'.space, e'.map.toContinuousMap t = e.map.toContinuousMap (r.toContinuousMap t)) :
    ∃! g : OddIsometry (T'.functions ⊤), e'.map = e.map.comp (oddLineMap r g) := by
  choose W hW H using fun t => e.exists_comp_eq e' hr (ht t)
  choose g hg using fun t => H t (W t) le_rfl
  have key {t} {O : Opens T'.space} (h : O ≤ W t) : e'.map.comp (oddLineMap (T'.incl O) 1) =
      e.map.comp (oddLineMap (r.comp (T'.incl O)) ((g t).map (T'.inclusion h).onGlobal)) := by
    have k := congrArg (Hom.comp · (oddLineMap (T'.inclusion h) 1)) (hg t)
    have hj := incl_comp_inclusion (M := T') h
    refine Eq.trans ?_ (k.trans ((comp_oddLineMap_one e.map _ _ _).trans
      (congrArg (fun i => e.map.comp (oddLineMap (r.comp i) _)) hj)))
    refine Eq.symm ((comp_oddLineMap_one e'.map _ _ _).trans ?_)
    rw [OddIsometry.map_identity]
    exact congrArg (fun i => e'.map.comp (oddLineMap i 1)) hj
  obtain ⟨k, hk, -⟩ := existsUnique_oddIsometry_of_cover (fun t => ⟨t, hW t⟩) g fun t t' =>
    e.cancel ((key inf_le_left).symm.trans (key inf_le_right))
  refine existsUnique_of_exists_of_unique ⟨k, oddLine_hom_ext_of_cover fun t => ⟨W t, hW t,
    (hg t).trans ?_⟩⟩ fun _ _ h h' => e.cancel (h.symm.trans h')
  exact (congrArg (fun g => e.map.comp (oddLineMap _ g)) (hk t)).symm.trans
    (comp_oddLineMap_one e.map r k _).symm

theorem isLocalHomeomorph_proj (Y : OddFamily S) : IsLocalHomeomorph Y.proj.toContinuousMap :=
  isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun y => by
    obtain ⟨c, hc, hy⟩ := Y.exists_chart y
    exact ⟨c.domain, c.domain.2.mem_nhds hy, (Y.isOpenEmbedding c hc).1⟩

end OddFamily

end Supermanifold

end
