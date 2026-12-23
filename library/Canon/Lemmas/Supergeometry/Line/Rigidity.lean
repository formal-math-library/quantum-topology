import Canon.Lemmas.Supergeometry.ConstantHom
import Canon.Lemmas.Supergeometry.DomainPoints
import Canon.Lemmas.Supergeometry.HomCover
import Canon.Lemmas.Supergeometry.LineLocalIsometry

/-!
# Rigidity of the isometries of the super Euclidean line

An isometry of the line over a supermanifold `S` that fixes the coordinates of a chart near a point
is the identity near the image of this point in `S`.

## Main results

* `Supermanifold.LineChart.IsOpenEmbedding.exists_restrict_eq_one`
-/

open TopologicalSpace Set

noncomputable section

universe u

namespace Supermanifold

open SuperCommAlgebra (LinePoint LineIsometry)

/-- A function of square one is, near each point, one or minus one. -/
theorem exists_restrict_eq_or {M : Supermanifold.{u}} {U : Opens M.space} {a : M.functions U}
    (h : a * a = 1) {x : M.space} (hx : x ∈ U) :
    ∃ (V : Opens M.space) (hV : V ≤ U), x ∈ V ∧ (M.restrict hV a = 1 ∨ M.restrict hV a = -1) := by
  have key : ∀ b : M.functions U, b * b = 1 → M.evalAt ⟨x, hx⟩ b = 1 →
      ∃ (V : Opens M.space) (hV : V ≤ U), x ∈ V ∧ M.restrict hV b = 1 := fun b hb hb' => by
    obtain ⟨V, hV, hxV, hu⟩ := exists_isUnit_restrict (b + 1) ⟨x, hx⟩ (by
      rw [map_add, hb', map_one]
      norm_num)
    refine ⟨V, hV, hxV, sub_eq_zero.1 (hu.mul_right_eq_zero.1 ?_)⟩
    have : (b + 1) * (b - 1) = 0 := by
      rw [← sub_eq_zero.2 hb]
      noncomm_ring
    have := congrArg (M.restrict hV).toAlgHom this
    rwa [map_mul, map_sub, map_one, map_zero] at this
  have hs : M.evalAt ⟨x, hx⟩ a * M.evalAt ⟨x, hx⟩ a = 1 := by rw [← map_mul, h, map_one]
  rcases mul_self_eq_one_iff.1 hs with h1 | h1
  · obtain ⟨V, hV, hxV, e⟩ := key a h h1
    exact ⟨V, hV, hxV, .inl e⟩
  · obtain ⟨V, hV, hxV, e⟩ := key (-a) (by rwa [neg_mul_neg]) (by rw [map_neg, h1, neg_neg])
    exact ⟨V, hV, hxV,
      .inr (neg_eq_iff_eq_neg.1 ((map_neg (M.restrict hV).toAlgHom a).symm.trans e))⟩

/-- The coordinates of a morphism with values in the domain of a chart, as global functions. -/
theorem LineChart.map_pullTo {M T : Supermanifold.{u}} {c : LineChart M} {k : Hom T M}
    (hk : ∀ t, k t ∈ c.domain) {m : LinePoint (T.functions ⊤)}
    (h : (c.pullback k).coords = m.map (T.restrict le_top)) :
    c.coords.map (k.pullTo (W := ⊤) fun t _ => hk t) = m := by
  refine (congrArg (LinePoint.map (T.restrict (fun t _ => hk t :
    ⊤ ≤ Opens.comap k.toContinuousMap c.domain))) h).trans (LinePoint.ext ?_ ?_) <;>
  exact (T.restrict_restrict _ _ _).trans (T.restrict_refl _ _)

/-- The odd coordinate of a chart does not vanish on an open set with points. -/
theorem LineChart.IsOpenEmbedding.restrict_odd_ne_zero {M S : Supermanifold.{0}} {p : Hom M S}
    {c : LineChart M} (hc : c.IsOpenEmbedding p) {W : Opens M.space} (hW : W ≤ c.domain)
    {y : M.space} (hy : y ∈ W) : M.restrict hW c.coords.odd ≠ 0 := fun h => by
  let T := superDomain 0 1 ⊤
  let m : LinePoint (T.functions ⊤) :=
    ⟨algebraMap ℝ _ (M.evalAt ⟨y, hW hy⟩ c.coords.time), oddCoordinate 0,
      (T.functions ⊤).parity.commutes _, parity_oddCoordinate 0⟩
  have hm (t : (⊤ : Opens T.space)) : T.evalAt t m.time = M.evalAt ⟨y, hW hy⟩ c.coords.time :=
    (T.evalAt t).commutes _
  obtain ⟨g, ⟨hg, hp, hgm⟩, -⟩ := hc.2 T (.const T (p y)) m fun t => ⟨⟨y, hW hy⟩,
    Prod.ext rfl (hm t).symm⟩
  have hgy (t : T.space) : g t ∈ W := by
    have e := hc.1.injective (a₁ := ⟨g t, hg t⟩) (a₂ := ⟨y, hW hy⟩)
      ((position_of_coords_eq hg hp hgm t).trans (Prod.ext rfl (hm ⟨t, trivial⟩)))
    exact (congrArg (fun z : c.domain => z.1 ∈ W) e).mpr hy
  have e : g.pullTo (V := W) (W := ⊤) (fun t _ => hgy t) (M.restrict hW c.coords.odd) =
      (oddCoordinate 0 : T.functions ⊤) := by
    refine (congrArg (fun k : SuperCommAlgebra.Hom _ _ => k c.coords.odd)
      (g.pullTo_comp_restrict (W := ⊤) (fun t _ => hgy t) hW)).trans ?_
    refine (congrArg (T.restrict (fun t _ => hg t : ⊤ ≤ Opens.comap g.toContinuousMap c.domain))
      (congrArg LinePoint.odd hgm)).trans ?_
    exact (T.restrict_restrict _ _ _).trans (T.restrict_refl _ _)
  rw [h, map_zero] at e
  have h' : (Pi.single 0 1 : Fin 1 → ℝ) = 0 := ExteriorAlgebra.ι_leftInverse.injective
    ((congrFun (congrArg Subtype.val e) ⟨0, ⟨0, trivial⟩, trivial, rfl⟩).symm.trans
      (map_zero _).symm)
  simpa using congrFun h' 0

/-- An isometry that fixes the coordinates of a chart near a point is the identity near the image of
the point. -/
theorem LineChart.IsOpenEmbedding.exists_map_eq_one {M S : Supermanifold.{0}} {p : Hom M S}
    {c : LineChart M} (hc : c.IsOpenEmbedding p) {V : Opens S.space}
    {g : LineIsometry (S.functions V)} {W : Opens M.space} (hW : W ≤ c.domain)
    (hV : W ≤ Opens.comap p.toContinuousMap V) {y : M.space} (hy : y ∈ W)
    (h : (g.map (p.pullTo hV)).apply (c.coords.map (M.restrict hW)) =
      c.coords.map (M.restrict hW)) :
    ∃ (V' : Opens S.space) (h' : V' ≤ V), p y ∈ V' ∧ g.map (S.restrict h') = 1 := by
  have hP := hc.1.isOpenMap _ (W.2.preimage continuous_subtype_val)
  let t₀ : ℝ := M.evalAt ⟨y, hW hy⟩ c.coords.time
  have hmem : (p y, t₀) ∈ c.position p '' {y | y.1 ∈ W} := ⟨⟨y, hW hy⟩, hy, rfl⟩
  obtain ⟨A, B, hA, hB, hyA, htB, hAB⟩ := isOpen_prod_iff.1 hP _ _ hmem
  let V₁ : Opens S.space := ⟨A, hA⟩
  let T := S.sub V₁
  let m : LinePoint (T.functions ⊤) :=
    ⟨algebraMap ℝ _ t₀, 0, (T.functions ⊤).parity.commutes _, by rw [map_zero, neg_zero]⟩
  have hm (t : (⊤ : Opens T.space)) : T.evalAt t m.time = t₀ := (T.evalAt t).commutes _
  have hAB' (t : T.space) : ∃ x : c.domain, x.1 ∈ W ∧ c.position p x = (t.1, t₀) :=
    hAB (mk_mem_prod t.2 htB)
  obtain ⟨k, ⟨hk, hkp, hkm⟩, -⟩ := hc.2 T (S.incl V₁) m fun t =>
    (hAB' t.1).imp fun x hx => hx.2.trans (Prod.ext rfl (hm t).symm)
  have hkW (t : T.space) : k t ∈ W := by
    obtain ⟨x, hx, e⟩ := hAB' t
    have e' : c.position p ⟨k t, hk t⟩ = (t.1, t₀) :=
      (position_of_coords_eq hk hkp hkm t).trans (Prod.ext rfl (hm ⟨t, trivial⟩))
    exact (congrArg (fun z : c.domain => z.1 ∈ W) (hc.1.injective (e.trans e'.symm))).mp hx
  have hle (t : T.space) : t.1 ∈ V := (congrArg (fun f : Hom T S => f t ∈ V) hkp).mp (hV (hkW t))
  let r : SuperCommAlgebra.Hom (S.functions V) (T.functions ⊤) :=
    (S.incl V₁).pullTo fun t _ => hle t
  have hkW' : (⊤ : Opens T.space) ≤ Opens.comap k.toContinuousMap W := fun t _ => hkW t
  have hfix : (g.map r).apply m = m := by
    have e := congrArg (LinePoint.map (k.pullTo hkW')) h
    have hc' : (c.coords.map (M.restrict hW)).map (k.pullTo hkW') = m := by
      refine Eq.trans (LinePoint.ext ?_ ?_) (c.map_pullTo hk hkm)
      exacts [congrArg (fun f : SuperCommAlgebra.Hom _ _ => f c.coords.time)
        (k.pullTo_comp_restrict hkW' hW), congrArg (fun f : SuperCommAlgebra.Hom _ _ =>
          f c.coords.odd) (k.pullTo_comp_restrict hkW' hW)]
    rw [LineIsometry.map_apply, LineIsometry.map_map, hc', p.pullTo_comp_pullTo k hV hkW'] at e
    exact (congrArg (fun f => (LineIsometry.map f g).apply m)
      (Hom.pullTo_congr hkp _ _)).symm.trans e
  have htrans : r g.translation = 0 := by
    have e := congrArg LinePoint.odd hfix
    exact (add_zero _).symm.trans ((congrArg (_ + ·) (mul_zero (g.map r).sign).symm).trans e)
  have hshift : r g.shift = 0 := by
    have e : (g.map r).shift + m.time + (g.map r).translation * ((g.map r).sign * m.odd) = m.time :=
      congrArg LinePoint.time hfix
    rw [show m.odd = 0 from rfl, mul_zero, mul_zero, add_zero] at e
    exact add_eq_right.1 e
  obtain ⟨V₂, hV₂, hyV, hsign⟩ := exists_restrict_eq_or (M := T)
    (g.map r).oddIsometry.sign_mul_sign (x := ⟨p y, hyA⟩) trivial
  have h' : subImage V₂ ≤ V := by
    rintro _ ⟨t, -, rfl⟩
    exact hle t
  have hr (a : S.functions V) : S.restrict h' a = T.restrict hV₂ (r a) :=
    ((congrArg (T.restrict hV₂) (S.restrict_restrict _ _ a)).trans (S.restrict_restrict _ _ a)).symm
  have h0 : T.restrict hV₂ 0 = 0 := map_zero (T.restrict hV₂).toAlgHom
  refine ⟨subImage V₂, h', ⟨_, hyV, rfl⟩, LineIsometry.ext ((hr _).trans ((congrArg _ hshift).trans
    h0)) (SuperCommAlgebra.OddIsometry.ext ((hr _).trans (hsign.resolve_right fun hn => ?_))
      ((hr _).trans ((congrArg _ htrans).trans h0)))⟩
  let W' : Opens M.space := W ⊓ Opens.comap p.toContinuousMap (subImage V₂)
  have hW' : W' ≤ Opens.comap p.toContinuousMap (subImage V₂) := inf_le_right
  have hWW : W' ≤ W := inf_le_left
  have hq (a : S.functions V) : M.restrict hWW (p.pullTo hV a) = p.pullTo hW' (S.restrict h' a) :=
    congrArg (fun f : SuperCommAlgebra.Hom _ _ => f a)
      ((p.restrict_comp_pullTo hV hWW).trans (p.pullTo_comp_restrict hW' h').symm)
  have e : M.restrict hWW (p.pullTo hV g.translation + p.pullTo hV g.sign *
      M.restrict hW c.coords.odd) = M.restrict hWW (M.restrict hW c.coords.odd) :=
    congrArg (fun m : LinePoint _ => M.restrict hWW m.odd) h
  have ht : S.restrict h' g.translation = 0 := (hr _).trans ((congrArg _ htrans).trans h0)
  have hs : S.restrict h' g.sign = -1 := (hr _).trans hn
  rw [map_add, map_mul, hq, hq, ht, hs, map_neg, map_one, map_zero, zero_add, neg_one_mul,
    M.restrict_restrict] at e
  exact hc.restrict_odd_ne_zero (hWW.trans hW) (show y ∈ W' from ⟨hy, _, hyV, rfl⟩)
    ((smul_eq_zero_iff_right two_ne_zero).1 ((two_smul ℝ _).trans
      (add_eq_zero_iff_eq_neg.2 e.symm)))

namespace LineChart

/-- Near the point `y` the isometry `g` over the parameter space sends the coordinates `c` to
`c'`. -/
def SendsAt {M S : Supermanifold.{u}} (p : Hom M S) (c c' : LineChart M) {V : Opens S.space}
    (g : LineIsometry (S.functions V)) (y : M.space) : Prop :=
  ∃ (W : Opens M.space) (h : W ≤ c.domain) (h' : W ≤ c'.domain)
    (hV : W ≤ Opens.comap p.toContinuousMap V), y ∈ W ∧
      c'.coords.map (M.restrict h') = (g.map (p.pullTo hV)).apply (c.coords.map (M.restrict h))

theorem map_restrict_restrict {M : Supermanifold.{u}} {U V W : Opens M.space} (h : U ≤ V)
    (h' : V ≤ W) (m : LinePoint (M.functions W)) :
    (m.map (M.restrict h')).map (M.restrict h) = m.map (M.restrict (h.trans h')) :=
  LinePoint.ext (M.restrict_restrict _ _ _) (M.restrict_restrict _ _ _)

variable {M S : Supermanifold.{0}} {p : Hom M S} {c c' c'' : LineChart M} {V V' : Opens S.space}
  {g : LineIsometry (S.functions V)} {g' : LineIsometry (S.functions V')} {y : M.space}

theorem SendsAt.restrict (h : SendsAt p c c' g y) {X : Opens M.space} (hX : y ∈ X) :
    ∃ (W : Opens M.space) (_ : W ≤ X) (h : W ≤ c.domain) (h' : W ≤ c'.domain)
      (hV : W ≤ Opens.comap p.toContinuousMap V), y ∈ W ∧
        c'.coords.map (M.restrict h') =
          (g.map (p.pullTo hV)).apply (c.coords.map (M.restrict h)) := by
  obtain ⟨W, hW, hW', hV, hy, e⟩ := h
  refine ⟨W ⊓ X, inf_le_right, inf_le_left.trans hW, inf_le_left.trans hW',
    inf_le_left.trans hV, ⟨hy, hX⟩, ?_⟩
  have := congrArg (LinePoint.map (M.restrict (inf_le_left : W ⊓ X ≤ W))) e
  rwa [LineIsometry.map_apply, map_restrict_restrict, map_restrict_restrict, LineIsometry.map_map,
    p.restrict_comp_pullTo] at this

/-- The isometry that sends one chart to another is unique near the image of each point. -/
theorem SendsAt.unique (hc : c.IsOpenEmbedding p) (h : SendsAt p c c' g y)
    (h' : SendsAt p c c' g' y) : ∃ (V₂ : Opens S.space) (h : V₂ ≤ V) (h' : V₂ ≤ V'),
      p y ∈ V₂ ∧ g.map (S.restrict h) = g'.map (S.restrict h') := by
  obtain ⟨X, -, hX, hX', hV, hy, e⟩ := h.restrict (X := ⊤) trivial
  obtain ⟨W, hWX, hW, hW', hV', hy', e'⟩ := h'.restrict hy
  have e₁ := congrArg (LinePoint.map (M.restrict hWX)) e
  rw [LineIsometry.map_apply, map_restrict_restrict, map_restrict_restrict, LineIsometry.map_map,
    p.restrict_comp_pullTo, e'] at e₁
  have hWV : W ≤ Opens.comap p.toContinuousMap (V ⊓ V') := fun x hx => ⟨hV (hWX hx), hV' hx⟩
  obtain ⟨V₂, hV₂, hyV, hk⟩ := hc.exists_map_eq_one hW hWV
    (g := (g'.map (S.restrict inf_le_right))⁻¹ * g.map (S.restrict inf_le_left)) hy' (by
      rw [LineIsometry.map_mul, LineIsometry.apply_mul, LineIsometry.map_map,
        p.pullTo_comp_restrict, ← e₁, ← p.pullTo_comp_restrict hWV inf_le_right,
        ← LineIsometry.map_map, ← LineIsometry.apply_mul, ← LineIsometry.map_mul, inv_mul_cancel]
      exact (congrArg (LineIsometry.apply · _) (LineIsometry.mapHom _).map_one).trans
        (LineIsometry.apply_one _))
  refine ⟨V₂, hV₂.trans inf_le_left, hV₂.trans inf_le_right, hyV, ?_⟩
  have hr {U : Opens S.space} (h : V ⊓ V' ≤ U) (k : LineIsometry (S.functions U)) :
      (k.map (S.restrict h)).map (S.restrict hV₂) = k.map (S.restrict (hV₂.trans h)) :=
    LineIsometry.ext (S.restrict_restrict _ _ _) (SuperCommAlgebra.OddIsometry.ext
      (S.restrict_restrict _ _ _) (S.restrict_restrict _ _ _))
  rw [LineIsometry.map_mul, show LineIsometry.map _ _⁻¹ = _ from (LineIsometry.mapHom _).map_inv _,
    inv_mul_eq_one] at hk
  exact (hr _ g).symm.trans (hk.symm.trans (hr _ g'))

theorem SendsAt.congr (h : SendsAt p c c' g y) {V₂ : Opens S.space} (hV : V₂ ≤ V) (hV' : V₂ ≤ V')
    (hy : p y ∈ V₂) (e : g.map (S.restrict hV) = g'.map (S.restrict hV')) :
    SendsAt p c c' g' y := by
  obtain ⟨W, hWX, hW, hW', hWV, hyW, e'⟩ := h.restrict (X := Opens.comap p.toContinuousMap V₂) hy
  refine ⟨W, hW, hW', fun x hx => hV' (hWX hx), hyW, e'.trans ?_⟩
  rw [← p.pullTo_comp_restrict hWX hV, ← p.pullTo_comp_restrict hWX hV', ← LineIsometry.map_map,
    ← LineIsometry.map_map, e]

end LineChart

/-- Near the point `x` two morphisms agree. -/
def Hom.AgreeAt {M N : Supermanifold.{u}} (f f' : Hom M N) (x : M.space) : Prop :=
  ∃ U : Opens M.space, x ∈ U ∧ f.comp (M.incl U) = f'.comp (M.incl U)

theorem Hom.pullTo_eq_of_comp_incl {M N : Supermanifold.{u}} {f f' : Hom M N} {U : Opens M.space}
    (e : f.comp (M.incl U) = f'.comp (M.incl U)) {V : Opens N.space} {W : Opens M.space}
    (hW : W ≤ U) (h : W ≤ Opens.comap f.toContinuousMap V)
    (h' : W ≤ Opens.comap f'.toContinuousMap V) : f.pullTo h = f'.pullTo h' := by
  refine SuperCommAlgebra.Hom.ext (funext fun a => ?_)
  have key (k : Hom M N) (hk : W ≤ Opens.comap k.toContinuousMap V) (l : Hom (M.sub U) N)
      (hl : l = k.comp (M.incl U)) (hl' : W ≤ subImage (Opens.comap l.toContinuousMap V)) :
      M.restrict hl' (l.pullback V a) = k.pullTo hk a := by
    subst hl
    exact M.restrict_restrict _ _ _
  have hf : W ≤ subImage (Opens.comap (f.comp (M.incl U)).toContinuousMap V) := fun x hx =>
    ⟨⟨x, hW hx⟩, h hx, rfl⟩
  exact (key f h _ rfl hf).symm.trans (key f' h' _ e hf)

/-- The flip of a family, which changes the sign of odd functions, differs from the identity near
every point. -/
theorem LineFamily.not_agreeNear_flip {S : Supermanifold.{0}} (Y : LineFamily S)
    {A : Set Y.total.space} (hA : A.Nonempty) :
    ¬ (LocalHom.ofHom (parityHom Y.total)).AgreeNear A (.ofHom (.id Y.total)) := by
  rintro ⟨U, hU, hU', hAU, e⟩
  obtain ⟨y, hyA⟩ := hA
  obtain ⟨c, hc, hy⟩ := Y.exists_chart y
  have e₁ : (parityHom Y.total).comp (Y.total.incl U) = (Hom.id _).comp (Y.total.incl U) :=
    (congrArg (parityHom Y.total).comp (incl_comp_inclusion hU)).symm.trans
      (e.trans (incl_comp_inclusion hU'))
  have e₂ := Hom.pullTo_eq_of_comp_incl e₁ (V := c.domain) (W := U ⊓ c.domain) inf_le_left
    inf_le_right inf_le_right
  have e₃ : Y.total.restrict (inf_le_right : U ⊓ c.domain ≤ _) (-c.coords.odd) =
      Y.total.restrict inf_le_right c.coords.odd := by
    rw [← c.coords.parity_odd]
    exact congrArg (fun k : SuperCommAlgebra.Hom _ _ => k c.coords.odd) e₂
  rw [map_neg, neg_eq_iff_add_eq_zero, ← two_smul ℝ, smul_eq_zero_iff_right two_ne_zero] at e₃
  exact (Y.isOpenEmbedding c hc).restrict_odd_ne_zero inf_le_right
    (show y ∈ U ⊓ c.domain from ⟨hAU hyA, hy⟩) e₃

theorem Hom.AgreeAt.apply_eq {M N : Supermanifold.{u}} {f f' : Hom M N} {x : M.space}
    (h : f.AgreeAt f' x) : f x = f' x :=
  let ⟨U, hx, e⟩ := h
  congrArg (fun k : Hom (M.sub U) N => k ⟨x, hx⟩) e

theorem LineChart.SendsAt.of_agreeAt {M N S : Supermanifold.{0}} {p : Hom M S} {c : LineChart M}
    {f f' : Hom M N} {c' : LineChart N} {V : Opens S.space} {g : LineIsometry (S.functions V)}
    {y : M.space} (h : SendsAt p c (c'.pullback f') g y) (hf : f.AgreeAt f' y) :
    SendsAt p c (c'.pullback f) g y := by
  obtain ⟨U, hyU, e⟩ := hf
  obtain ⟨X, hXU, h₁, h₂, hV, hyX, e'⟩ := h.restrict hyU
  have h₃ : X ≤ Opens.comap f.toContinuousMap c'.domain := fun x hx =>
    (congrArg (fun k : Hom (M.sub U) N => k ⟨x, hXU hx⟩ ∈ c'.domain) e).mpr (h₂ hx)
  exact ⟨X, h₁, h₃, hV, hyX, (congrArg (LinePoint.map · c'.coords)
    (Hom.pullTo_eq_of_comp_incl e hXU h₃ h₂)).trans e'⟩

/-- Morphisms over the same map of parameters that are given in coordinates by the same isometry near
a point agree near this point. -/
theorem LineChart.SendsAt.agreeAt {M N S T : Supermanifold.{0}} {p : Hom M S} {r : Hom N T}
    {c : LineChart M} {c' : LineChart N} (hc' : c'.IsOpenEmbedding r) {f f' : Hom M N}
    (hf : r.comp f = r.comp f') {V : Opens S.space} {g : LineIsometry (S.functions V)} {y : M.space}
    (h : SendsAt p c (c'.pullback f) g y) (h' : SendsAt p c (c'.pullback f') g y) :
    f.AgreeAt f' y := by
  obtain ⟨X, -, a₁, a₂, a₃, hyX, e₁⟩ := h.restrict (X := ⊤) trivial
  obtain ⟨U, hUX, b₁, b₂, b₃, hyU, e₂⟩ := h'.restrict hyX
  have e₃ := congrArg (LinePoint.map (M.restrict hUX)) e₁
  rw [LineIsometry.map_apply, LineChart.map_restrict_restrict, LineChart.map_restrict_restrict,
    LineIsometry.map_map, p.restrict_comp_pullTo, ← e₂] at e₃
  refine ⟨U, hyU, hc'.hom_ext (fun t => a₂ (hUX t.2)) (fun t => b₂ t.2) ?_ ?_⟩
  · rw [← Hom.comp_assoc, hf, Hom.comp_assoc]
  · have hU : (⊤ : Opens (M.sub U).space) ≤ Opens.comap (M.incl U).toContinuousMap U :=
      fun t _ => t.2
    have key (k : Hom M N) (hk : U ≤ Opens.comap k.toContinuousMap c'.domain) :
        (c'.coords.map (k.pullTo hk)).map ((M.incl U).pullTo hU) =
          c'.coords.map ((k.comp (M.incl U)).pullTo fun t ht => hk (hU ht)) :=
      congrArg (LinePoint.map · c'.coords) (k.pullTo_comp_pullTo (M.incl U) hk hU)
    exact (key f (hUX.trans a₂)).symm.trans
      ((congrArg (LinePoint.map ((M.incl U).pullTo hU)) e₃).trans (key f' b₂))

namespace LineFamily.Isometry

variable {S : Supermanifold.{0}} {Z Y : LineFamily S} (φ φ' : Isometry (.id S) Z Y)

/-- Whether two isometries agree near a point is the same for points of a fibre that are near to
each other. -/
theorem exists_agreeAt (y : Z.total.space) : ∃ N : Opens Z.total.space, y ∈ N ∧
    ∀ z ∈ N, ∀ z' ∈ N, Z.proj z = Z.proj z' → φ.map.AgreeAt φ'.map z →
      φ.map.AgreeAt φ'.map z' := by
  by_cases h : φ.map y = φ'.map y
  · obtain ⟨c', hc', hy'⟩ := Z.exists_chart y
    obtain ⟨c, hc, hy⟩ := Y.exists_chart (φ.map y)
    obtain ⟨V, g, W, h₁, h₂, hV, hyW, e⟩ := φ.isometricAt c' hc' c hc y hy' hy
    obtain ⟨V', g', W', h₁', h₂', hV', hyW', e'⟩ := φ'.isometricAt c' hc' c hc y hy'
      (show φ'.map y ∈ c.domain from h ▸ hy)
    have hs (z : Z.total.space) (hz : z ∈ W) : LineChart.SendsAt Z.proj c' (c.pullback φ.map) g z :=
      ⟨W, h₁, h₂, hV, hz, e⟩
    have hs' (z : Z.total.space) (hz : z ∈ W') :
        LineChart.SendsAt Z.proj c' (c.pullback φ'.map) g' z := ⟨W', h₁', h₂', hV', hz, e'⟩
    refine ⟨W ⊓ W', ⟨hyW, hyW'⟩, fun z hz z' hz' hp hag => ?_⟩
    obtain ⟨V₂, hV₂, hV₂', hzV, ek⟩ :=
      (hs z hz.1).unique (Z.isOpenEmbedding c' hc') ((hs' z hz.2).of_agreeAt hag)
    exact ((hs z' hz'.1).congr hV₂ hV₂' (hp ▸ hzV) ek).agreeAt (Y.isOpenEmbedding c hc)
      (φ.proj_comp.trans φ'.proj_comp.symm) (hs' z' hz'.2)
  · obtain ⟨A, B, hA, hB, hyA, hyB, hAB⟩ := t2_separation h
    refine ⟨⟨φ.map ⁻¹' A ∩ φ'.map ⁻¹' B, (hA.preimage φ.map.toContinuousMap.continuous).inter
      (hB.preimage φ'.map.toContinuousMap.continuous)⟩, ⟨hyA, hyB⟩, fun z hz _ _ _ hag => ?_⟩
    exact (disjoint_left.1 hAB hz.1 (hag.apply_eq ▸ hz.2)).elim

theorem agreeAt_of_isPreconnected {P : Set Z.total.space} (hP : IsPreconnected P)
    (h : ∀ x ∈ P, ∀ y ∈ P, Z.proj x = Z.proj y) {x y : Z.total.space} (hx : x ∈ P) (hy : y ∈ P)
    (hxy : φ.map.AgreeAt φ'.map x) : φ.map.AgreeAt φ'.map y := by
  refine hP.induction₂' (fun a b => φ.map.AgreeAt φ'.map a → φ.map.AgreeAt φ'.map b)
    (fun z hz => ?_) (fun _ _ _ _ _ _ h₁ h₂ h => h₂ (h₁ h)) hx hy hxy
  obtain ⟨N, hzN, hN⟩ := φ.exists_agreeAt φ' z
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (N.2.mem_nhds hzN)] with w hw hwN
  exact ⟨hN z hzN w hwN (h z hz w hw), hN w hwN z hzN (h w hw z hz)⟩

end LineFamily.Isometry

/-- An isometry that is defined on an open subset, on a smaller open subset. -/
def LineFamily.IsIsometry.restrict {S S' : Supermanifold.{u}} {f : Hom S' S} {Y' : LineFamily S'}
    {Y : LineFamily S} {κ : LocalHom Y'.total Y.total} (h : IsIsometry f Y' Y κ)
    {U : Opens Y'.total.space} (hU : U ≤ κ.domain) : Isometry f (Y'.sub U) Y where
  map := κ.map.comp (Y'.total.inclusion hU)
  proj_comp := (Hom.comp_assoc _ _ _).symm.trans ((congrArg (Hom.comp · (Y'.total.inclusion hU))
    h.1).trans (congrArg (fun k => f.comp (Y'.proj.comp k)) (incl_comp_inclusion hU)))
  isometricAt := by
    rintro _ ⟨c', hc', rfl⟩ c hc y hy hy'
    have h' := (h.2 c' hc' c hc (Y'.total.inclusion hU y) hy hy').pullback
      (f := Y'.total.inclusion hU)
    have e : (c'.pullback (Y'.total.incl κ.domain)).pullback (Y'.total.inclusion hU) =
      c'.pullback (Y'.total.incl U) := congrArg c'.pullback (incl_comp_inclusion hU)
    rw [Hom.comp_assoc, incl_comp_inclusion, e] at h'
    exact h'

theorem Hom.AgreeAt.comp {L M N : Supermanifold.{u}} {f f' : Hom M N} {g : Hom L M} {x : L.space}
    (h : f.AgreeAt f' (g x)) : (f.comp g).AgreeAt (f'.comp g) x := by
  obtain ⟨U, hx, e⟩ := h
  have hg : ∀ t, g.comp (L.incl (Opens.comap g.toContinuousMap U)) t ∈ U := fun t => t.2
  refine ⟨Opens.comap g.toContinuousMap U, hx, ?_⟩
  rw [Hom.comp_assoc, Hom.comp_assoc, ← incl_comp_lift _ hg, ← Hom.comp_assoc, e, Hom.comp_assoc]

/-- Morphisms that agree near every point are equal. -/
theorem Hom.ext_of_agreeAt {M N : Supermanifold.{u}} {f f' : Hom M N} (h : ∀ x, f.AgreeAt f' x) :
    f = f' := by
  choose U hU e using h
  refine (existsUnique_hom_of_cover (O := U) (fun x => ⟨x, hU x⟩) (fun x => f.comp (M.incl (U x)))
    fun x y => ?_).unique (fun _ => rfl) fun x => (e x).symm
  rw [Hom.comp_assoc, Hom.comp_assoc, incl_comp_inclusion, incl_comp_inclusion]

/-- Morphisms that are defined on open subsets and agree near every point of `A` agree near `A`. -/
theorem LocalHom.agreeNear_of_agreeAt {M N : Supermanifold.{u}} {κ κ' : LocalHom M N}
    {U : Opens M.space} (h : U ≤ κ.domain) (h' : U ≤ κ'.domain) {A : Set M.space} (hA : A ⊆ U)
    (e : ∀ x : U, x.1 ∈ A →
      (κ.map.comp (M.inclusion h)).AgreeAt (κ'.map.comp (M.inclusion h')) x) :
    κ.AgreeNear A κ' := by
  let E : Opens U := ⟨{x | (κ.map.comp (M.inclusion h)).AgreeAt (κ'.map.comp (M.inclusion h')) x},
    isOpen_iff_mem_nhds.2 fun x ⟨V, hx, e⟩ =>
      Filter.mem_of_superset (V.2.mem_nhds hx) fun y hy => ⟨V, hy, e⟩⟩
  have hE : subImage E ≤ U := image_subset_iff.2 fun x _ => x.2
  refine ⟨subImage E, hE.trans h, hE.trans h', fun y hy => ⟨⟨y, hA hy⟩, e _ hy, rfl⟩,
    Hom.ext_of_agreeAt fun x => ?_⟩
  obtain ⟨_, x, hx, rfl⟩ := x
  have key (κ : LocalHom M N) (h : U ≤ κ.domain) : κ.map.comp (M.inclusion (hE.trans h)) =
      (κ.map.comp (M.inclusion h)).comp (M.inclusion hE) := by
    rw [Hom.comp_assoc, inclusion_comp_inclusion]
  rw [key κ h, key κ' h']
  exact Hom.AgreeAt.comp hx

/-- Morphisms that are defined on open subsets and agree near `A` agree near the points of `A`. -/
theorem LocalHom.AgreeNear.agreeAt {M N : Supermanifold.{u}} {κ κ' : LocalHom M N}
    {A : Set M.space} (h : κ.AgreeNear A κ') {D : Opens M.space} (hD : D ≤ κ.domain)
    (hD' : D ≤ κ'.domain) {x : D} (hx : x.1 ∈ A) :
    (κ.map.comp (M.inclusion hD)).AgreeAt (κ'.map.comp (M.inclusion hD')) x := by
  obtain ⟨U, hU, hU', hAU, e⟩ := h
  have hU₀ : ∀ t, ((M.incl D).comp ((M.sub D).incl (Opens.comap (M.incl D).toContinuousMap U))) t ∈
      U := fun t => t.2
  have key {V : Opens M.space} (hUV : U ≤ V) (hDV : D ≤ V) : (M.inclusion hDV).comp ((M.sub D).incl
      (Opens.comap (M.incl D).toContinuousMap U)) = (M.inclusion hUV).comp (Hom.lift _ hU₀) := by
    refine incl_comp_injective ?_
    rw [← Hom.comp_assoc, ← Hom.comp_assoc, incl_comp_inclusion, incl_comp_inclusion,
      incl_comp_lift]
  refine ⟨Opens.comap (M.incl D).toContinuousMap U, hAU hx, ?_⟩
  exact (congrArg κ.map.comp (key hU hD)).trans ((congrArg (Hom.comp · _) e).trans
    (congrArg κ'.map.comp (key hU' hD')).symm)

/-- Isometries of families that are defined on open subsets and agree near a point of each fibre of
a set with connected fibres agree near this set. -/
theorem LineFamily.IsIsometry.agreeNear {S : Supermanifold.{0}} {Y' Y : LineFamily S}
    {κ κ' : LocalHom Y'.total Y.total} (h : IsIsometry (.id S) Y' Y κ)
    (h' : IsIsometry (.id S) Y' Y κ') {A C : Set Y'.total.space} (hC : C ⊆ κ.domain)
    (hC' : C ⊆ κ'.domain) (hA : κ.AgreeNear A κ')
    (hP : ∀ y ∈ C, ∃ P ⊆ C, IsPreconnected P ∧ y ∈ P ∧ (P ∩ A).Nonempty ∧
      ∀ x ∈ P, Y'.proj x = Y'.proj y) : κ.AgreeNear C κ' := by
  let D := κ.domain ⊓ κ'.domain
  let φ := h.restrict (inf_le_left : D ≤ κ.domain)
  let φ' := h'.restrict (inf_le_right : D ≤ κ'.domain)
  refine LocalHom.agreeNear_of_agreeAt inf_le_left inf_le_right (subset_inter hC hC')
    fun y hy => ?_
  obtain ⟨P, hPC, hP, hyP, ⟨x, hxP, hxA⟩, hp⟩ := hP y hy
  have hP' : IsPreconnected (Subtype.val ⁻¹' P : Set D) :=
    Topology.IsInducing.subtypeVal.isPreconnected_image.1 ((congrArg IsPreconnected
      (image_preimage_eq_of_subset (f := (Subtype.val : D → Y'.total.space)) fun z hz =>
        ⟨⟨z, hC (hPC hz), hC' (hPC hz)⟩, rfl⟩)).mpr hP)
  exact φ.agreeAt_of_isPreconnected φ' hP' (fun z hz w hw => (hp z.1 hz).trans (hp w.1 hw).symm)
    (x := ⟨x, hC (hPC hxP), hC' (hPC hxP)⟩) hxP hyP (hA.agreeAt _ _ hxA)

end Supermanifold

end
