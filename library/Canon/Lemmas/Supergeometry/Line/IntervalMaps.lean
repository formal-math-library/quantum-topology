import Canon.Lemmas.Supergeometry.Line.Interval
import Canon.Lemmas.Supergeometry.Line.Rigidity
import Canon.Lemmas.Supergeometry.Line.SubBordism
import Canon.Lemmas.Supergeometry.OddLine

/-!
# Maps between intervals

Isometries of the super Euclidean line over a superdomain are determined by what they do near the
points of time zero, and maps between intervals are determined by what they do at one end.
-/

open TopologicalSpace Set

noncomputable section

namespace Supermanifold

open SuperCommAlgebra (LinePoint LineIsometry ThetaPair)
open LineFamily (productCoords)
open LineFamily.GlobalCoords (onGlobal_comp_hom)

variable {p q : ℕ} {W : Opens (EuclideanSpace ℝ (Fin p))}
  {g g' g₁ g₂ : LineIsometry ((superDomain p q W).functions ⊤)}

theorem sendsAt_move (g : LineIsometry ((superDomain p q W).functions ⊤)) (x : overOpens W) :
    LineChart.SendsAt (line q W).proj (domainChart q (overOpens W))
      ((domainChart q (overOpens W)).pullback (move g)) g x := by
  refine ⟨⊤, le_rfl, fun _ _ => trivial, fun _ _ => trivial, trivial,
    ((productCoords q W).coords_move (productCoords q W) (.id _) g).trans
      (congrArg (LineIsometry.apply _) ?_)⟩
  exact (LinePoint.ext ((line q W).total.restrict_refl _ _)
    ((line q W).total.restrict_refl _ _)).symm

/-- Isometries of the line over a superdomain are determined by what they do near the points of time
zero. -/
theorem eq_of_agreeAt (h : ∀ s : W, ∃ x : overOpens W, lineParam x = s ∧
    (move g).AgreeAt (move g') x) : g = g' := by
  have key (s : W) : ∃ (V : Opens W) (hV : V ≤ ⊤), s ∈ V ∧
      g.map ((superDomain p q W).restrict hV) = g'.map ((superDomain p q W).restrict hV) := by
    obtain ⟨x, rfl, hx⟩ := h s
    obtain ⟨V, hV, hV', hxV, e⟩ := (sendsAt_move g x).unique
      (isOpenEmbedding_domainChart fun _ h => h) ((sendsAt_move g' x).of_agreeAt hx)
    exact ⟨V, hV, (proj_productLine x) ▸ hxV, e⟩
  choose V hV hs e using key
  have h {f : ∀ {B : SuperCommAlgebra}, LineIsometry B → B} (hf : ∀ {A B : SuperCommAlgebra}
      (r : SuperCommAlgebra.Hom A B) (k : LineIsometry A), r (f k) = f (k.map r)) : f g = f g' :=
    eq_of_locally_eq fun s _ => ⟨V s, hV s, hs s,
      (hf _ g).trans ((congrArg f (e s)).trans (hf _ g').symm)⟩
  exact LineIsometry.ext (h (f := fun k => k.shift) fun _ _ => rfl)
    (SuperCommAlgebra.OddIsometry.ext (h (f := fun k => k.sign) fun _ _ => rfl)
      (h (f := fun k => k.translation) fun _ _ => rfl))

theorem agreeAt_of_agreeNear {M N : Supermanifold.{0}} {f f' : Hom M N} {A : Set M.space}
    (h : (LocalHom.ofHom f).AgreeNear A (.ofHom f')) {x : M.space} (hx : x ∈ A) :
    f.AgreeAt f' x := by
  obtain ⟨U, hU, hU', hA, e⟩ := h
  refine ⟨U, hA hx, ?_⟩
  have key (k : Hom M N) : (k.comp (M.incl ⊤)).comp (M.inclusion hU) = k.comp (M.incl U) :=
    (Hom.comp_assoc _ _ _).trans (congrArg k.comp (incl_comp_inclusion hU))
  exact (key f).symm.trans (e.trans (key f'))

/-- The point zero of a fibre of the line. -/
theorem exists_zero (s : W) : ∃ x ∈ range (line q W).incl, lineParam (W := W) x = s := by
  have e := (initialLast p).apply_symm_apply (s.1, 0)
  exact ⟨⟨(initialLast p).symm (s.1, 0), mem_overOpens 0 s.1 s.2⟩,
    range_incl_line.superset (congrArg Prod.snd e), Subtype.ext (congrArg Prod.fst e)⟩

/-- Isometries that agree near the points of time zero agree near an interval. -/
theorem agreeNear_interval (h : ∀ s, 0 ≤ domainValue g.shift s) {Y : LineFamily (superDomain p q W)}
    {κ κ' : LocalHom (interval h).family.total Y.total}
    (hκ : LineFamily.IsIsometry (.id _) (interval h).family Y κ)
    (hκ' : LineFamily.IsIsometry (.id _) (interval h).family Y κ')
    (hC : (interval h).core ⊆ κ.domain) (hC' : (interval h).core ⊆ κ'.domain)
    (hA : κ.AgreeNear (range (line q W).incl) κ') : κ.AgreeNear (interval h).core κ' := by
  refine hκ.agreeNear hκ' hC hC' hA fun y hy => ?_
  have hy := (mem_core_interval h).1 hy
  have e (t : ℝ) := (initialLast p).apply_symm_apply (initial (p := p) y.1, t)
  let k (t : ℝ) : overOpens W := ⟨(initialLast p).symm (initial y.1, t), mem_overOpens t _ y.2⟩
  have hk : Continuous k := Continuous.subtype_mk ((initialLast p).symm.continuous.comp
    (continuous_const.prodMk continuous_id)) _
  have hp (t : ℝ) : lineParam (k t) = lineParam (W := W) y := Subtype.ext (congrArg Prod.fst (e t))
  have ht (t : ℝ) : lineTime (k t) = t := congrArg Prod.snd (e t)
  refine ⟨k '' Icc 0 (domainValue g.shift (lineParam (W := W) y)), ?_,
    isPreconnected_Icc.image k hk.continuousOn, ⟨lineTime (W := W) y, hy, ?_⟩,
    ⟨k 0, ⟨0, ⟨le_rfl, h _⟩, rfl⟩, range_incl_line.superset (ht 0)⟩, ?_⟩
  · rintro _ ⟨t, ht', rfl⟩
    refine (mem_core_interval h).2 ?_
    rw [ht, hp]
    exact ht'
  · exact Subtype.ext ((initialLast p).symm_apply_eq.2 rfl)
  · rintro _ ⟨t, -, rfl⟩
    exact (proj_productLine (k t)).trans ((hp t).trans (proj_productLine y).symm)

/-- A germ of isometries along an interval that is near the points of time zero the germ of an
isometry of the line is this germ. -/
theorem eq_mk_of_comp_outgoing (h : ∀ s, 0 ≤ domainValue g.shift s)
    {Y : LineFamily (superDomain p q W)} {B : Set Y.total.space} {a : Germ (interval h).core B}
    (ha : LineFamily.IsIsometricGerm (.id _) (interval h).family Y a)
    {f : Hom (line q W).total Y.total}
    (hf : LineFamily.IsIsometry (.id _) (interval h).family Y (.ofHom f))
    (hB : range (line q W).incl ⊆ (LocalHom.ofHom f).domain ∧
      (LocalHom.ofHom f).image (range (line q W).incl) ⊆ B)
    (e : a.comp (interval h).outgoing = Quot.mk _ ⟨.ofHom f, hB⟩) :
    ∃ hB', a = Quot.mk _ ⟨.ofHom f, hB'⟩ := by
  obtain ⟨κ, rfl, hκ⟩ := ha
  have hs : range (line q W).incl ⊆ (interval h).core := fun x hx =>
    have hx : lineTime (W := W) x = 0 := range_incl_line.subset hx
    (mem_core_interval h).2 ⟨hx.ge, hx.trans_le (h _)⟩
  have h₁ : κ.1.AgreeNear (range (line q W).incl) (.ofHom f) :=
    Germ.mk_eq_mk_iff.1 ((Germ.mk_comp_ofSubset κ hs).symm.trans e)
  have h₂ := agreeNear_interval h hκ hf κ.2.1 (fun _ _ => trivial) h₁
  exact ⟨⟨fun _ _ => trivial, h₂.symm.image_subset.trans κ.2.2⟩, Quot.sound h₂⟩

/-- Two intervals can only be glued to the interval of the product of the isometries. -/
theorem eq_mul_of_isGluing {h₁ : ∀ s, 0 ≤ domainValue g₁.shift s}
    {h₂ : ∀ s, 0 ≤ domainValue g₂.shift s} {h : ∀ s, 0 ≤ domainValue g.shift s}
    {a₁ : Germ (interval h₁).core (interval h).core}
    {a₂ : Germ (interval h₂).core (interval h).core} (ha : LineBordism.IsGluing a₁ a₂) :
    g = g₂ * g₁ := by
  obtain ⟨⟨i₁, i₂⟩, ⟨e₁, e₂, e₃⟩, -⟩ := ha
  obtain ⟨b₂, rfl⟩ := eq_mk_of_comp_outgoing h₂ i₂ (line q W).isIsometry_id _ e₂
  obtain ⟨b₁, rfl⟩ := eq_mk_of_comp_outgoing h₁ i₁ (moveIsometry g₂).isIsometry
    ⟨fun _ _ => trivial, (interval h₂).image_source_core_subset.trans
      ((LocalHom.image_ofHom_id _).superset.trans b₂.2)⟩
    (e₃.trans (Quot.sound (agreeNear_ofHom_comp (g := .id _) rfl _)))
  have e := (agreeNear_ofHom_comp (move_mul g₂ g₁) (range (line q W).incl)).symm.trans
    (Germ.mk_eq_mk_iff.1 e₁)
  exact (eq_of_agreeAt fun s => (exists_zero s).imp fun x hx =>
    ⟨hx.2, agreeAt_of_agreeNear e hx.1⟩).symm

/-- A map between intervals that is the identity at both ends only exists from an interval to
itself. -/
theorem eq_of_intervalMap {h : ∀ s, 0 ≤ domainValue g.shift s}
    {h' : ∀ s, 0 ≤ domainValue g'.shift s}
    (φ : LineBordism.Map (.id _) (interval h) (interval h')) (e : φ.onSource = .id _)
    (e' : φ.onTarget = .id _) : g = g' := by
  obtain ⟨a, ha, b, b', e₁, e₂⟩ := φ
  subst e e'
  obtain ⟨c, rfl⟩ := eq_mk_of_comp_outgoing h ha (line q W).isIsometry_id _
    (e₂.symm.trans (Germ.comp_id _))
  have k := (agreeNear_ofHom_comp (g := .id _) (f := move g) rfl (range (line q W).incl)).symm.trans
    (Germ.mk_eq_mk_iff.1 (e₁.symm.trans (Germ.comp_id _)))
  exact eq_of_agreeAt fun s => (exists_zero s).imp fun x hx => ⟨hx.2, agreeAt_of_agreeNear k hx.1⟩

/-- A morphism to the line over a superdomain factors through the core if and only if the time
is zero on it. -/
theorem exists_eq_incl_comp_iff {T : Supermanifold.{0}} (f : Hom T (line q W).total) :
    (∃ k : Hom T (line q W).core, f = (line q W).incl.comp k) ↔ f.onGlobal lineCoords.time = 0 := by
  constructor
  · rintro ⟨k, rfl⟩
    exact (onGlobal_comp _ k _).trans ((congrArg k.onGlobal (zeroIncl_last (mem_overOpens 0))).trans
      (map_zero k.onGlobal.toAlgHom))
  · intro h
    let r : Hom (line q W).total (line q W).core := toDomain (fun i => evenCoordinate i.castSucc)
      oddCoordinate (fun _ => parity_evenCoordinate _) (fun _ => parity_oddCoordinate _)
      fun x => ⟨initial x.1.1, x.1.2, fun i => evalAt_evenCoordinate x i.castSucc⟩
    have e (a) : ((line q W).incl.comp (r.comp f)).onGlobal a =
        f.onGlobal (r.onGlobal ((line q W).incl.onGlobal a)) :=
      (onGlobal_comp _ _ a).trans (onGlobal_comp r f _)
    refine ⟨r.comp f, hom_ext_coordinates (Fin.lastCases (h.trans ?_) fun i => ?_) fun j => ?_⟩
    · refine Eq.trans ?_ (e _).symm
      exact (congrArg f.onGlobal ((congrArg r.onGlobal (zeroIncl_odd (mem_overOpens 0) j)).trans
        (toDomain_oddCoordinate _ _ _ _ _ j))).symm
    · refine Eq.trans ?_ (e _).symm
      refine Eq.trans ?_ (congrArg (fun a => f.onGlobal (r.onGlobal a))
        (zeroIncl_last (mem_overOpens 0))).symm
      exact ((congrArg f.onGlobal (map_zero r.onGlobal.toAlgHom)).trans
        (map_zero f.onGlobal.toAlgHom)).symm
    · refine Eq.trans ?_ (e _).symm
      exact (congrArg f.onGlobal ((congrArg r.onGlobal
        (zeroIncl_castSucc (mem_overOpens 0) i)).trans (toDomain_evenCoordinate _ _ _ _ _ i))).symm

/-- The coordinates of the image of a family of points under an isometry. -/
theorem coords_move_comp (g : LineIsometry ((superDomain p q W).functions ⊤))
    {T : Supermanifold.{0}} (f : Hom T (line q W).total) :
    lineCoords.map ((move g).comp f).onGlobal =
      (g.map ((line q W).proj.comp f).onGlobal).apply (lineCoords.map f.onGlobal) := by
  refine (congrArg (LinePoint.map · lineCoords) (onGlobal_comp_hom _ _)).trans
    ((congrArg (LinePoint.map f.onGlobal) ((productCoords q W).coords_move
      (productCoords q W) (.id _) g)).trans ((LineIsometry.map_apply _ _ _).trans ?_))
  exact congrArg (LineIsometry.apply · (lineCoords.map f.onGlobal))
    (congrArg (LineIsometry.map · g) (onGlobal_comp_hom (line q W).proj f)).symm

/-- The time of the image of the core under an isometry. -/
theorem onGlobal_time_move_comp_incl (g : LineIsometry ((superDomain p q W).functions ⊤)) :
    ((move g).comp (line q W).incl).onGlobal lineCoords.time =
      ((line q W).proj.comp (line q W).incl).onGlobal g.shift +
        ((line q W).proj.comp (line q W).incl).onGlobal (g.translation * g.sign) *
          (line q W).incl.onGlobal lineCoords.odd := by
  have h₀ : (line q W).incl.onGlobal lineCoords.time = 0 := zeroIncl_last (mem_overOpens 0)
  refine (congrArg LinePoint.time (coords_move_comp g _)).trans (congrArg₂ (· + ·)
    ((congrArg (_ + ·) h₀).trans (add_zero _)) ((mul_assoc _ _ _).symm.trans
      (congrArg (· * _) (map_mul _ _ _).symm)))

theorem domainProj_even (h : ∀ x ∈ overOpens W, initial x ∈ W) (i : Fin p) :
    (domainProj q h).onGlobal (evenCoordinate i) = evenCoordinate i.castSucc := by
  rw [domainProj, toDomain_evenCoordinate]

theorem domainProj_odd (h : ∀ x ∈ overOpens W, initial x ∈ W) (j : Fin q) :
    (domainProj q h).onGlobal (oddCoordinate j) = oddCoordinate j.castSucc := by
  rw [domainProj, toDomain_oddCoordinate]

/-- A function `a + b θ` on the core of the line, with functions `a` and `b` of the parameters, only
vanishes if `a` and `b` do. -/
theorem eq_zero_of_core {a b : (superDomain p q W).functions ⊤}
    (h : ((line q W).proj.comp (line q W).incl).onGlobal a +
      ((line q W).proj.comp (line q W).incl).onGlobal b *
        (line q W).incl.onGlobal lineCoords.odd = 0) : a = 0 ∧ b = 0 := by
  let D := superDomain p q W
  let r := oddLineProj D
  let θ : (oddLine D).functions ⊤ := oddTheta ⊤
  let s : Hom (oddLine D) (line q W).core := toDomain (fun i => r.onGlobal (evenCoordinate i))
    (Fin.snoc (α := fun _ => (oddLine D).functions ⊤) (fun j => r.onGlobal (oddCoordinate j)) θ)
    (fun i => (r.onGlobal.map_parity _).symm.trans (congrArg _ (parity_evenCoordinate i)))
    (Fin.lastCases (by rw [Fin.snoc_last]; exact oddTheta_mem ⊤) fun j => by
      rw [Fin.snoc_castSucc]
      exact (r.onGlobal.map_parity _).symm.trans ((congrArg _ (parity_oddCoordinate j)).trans
        (map_neg r.onGlobal.toAlgHom _)))
    fun x => ⟨(r x).1, (r x).2, fun i => evalAt_onGlobal_evenCoordinate r i x⟩
  have e (b) : (((line q W).proj.comp (line q W).incl).comp s).onGlobal b =
      s.onGlobal ((line q W).incl.onGlobal ((line q W).proj.onGlobal b)) :=
    (onGlobal_comp _ _ b).trans (congrArg s.onGlobal (onGlobal_comp _ _ b))
  have hs : ((line q W).proj.comp (line q W).incl).comp s = r := by
    refine hom_ext_coordinates (fun i => ?_) fun j => ?_
    · refine (e _).trans ?_
      refine (congrArg (fun b => s.onGlobal ((line q W).incl.onGlobal b))
        (domainProj_even (fun _ h => h) i)).trans ?_
      exact (congrArg s.onGlobal (zeroIncl_castSucc (mem_overOpens 0) i)).trans
        (toDomain_evenCoordinate _ _ _ _ _ i)
    · refine (e _).trans ?_
      refine (congrArg (fun b => s.onGlobal ((line q W).incl.onGlobal b))
        (domainProj_odd (fun _ h => h) j)).trans ?_
      exact (congrArg s.onGlobal (zeroIncl_odd (mem_overOpens 0) j.castSucc)).trans
        ((toDomain_oddCoordinate _ _ _ _ _ j.castSucc).trans (Fin.snoc_castSucc _ _ _))
  have ho : s.onGlobal ((line q W).incl.onGlobal lineCoords.odd) = θ :=
    (congrArg s.onGlobal (zeroIncl_odd (mem_overOpens 0) (Fin.last q))).trans
      ((toDomain_oddCoordinate _ _ _ _ _ (Fin.last q)).trans (Fin.snoc_last _ _))
  let m (c : D.functions ⊤) : (oddLine D).functions ⊤ := ThetaPair.mk c 0
  have hm (c : D.functions ⊤) : s.onGlobal (((line q W).proj.comp (line q W).incl).onGlobal c) =
      m c := (onGlobal_comp _ s c).symm.trans
        ((congrArg (fun k : Hom _ _ => k.onGlobal c) hs).trans ((oddLine D).restrict_refl _ _))
  have h' : m a + m b * θ = 0 := by
    refine Eq.trans ?_ ((congrArg s.onGlobal h).trans (map_zero s.onGlobal.toAlgHom))
    refine Eq.trans ?_ (map_add s.onGlobal.toAlgHom _ _).symm
    exact congrArg₂ (· + ·) (hm a).symm ((congrArg₂ (· * ·) (hm b).symm ho.symm).trans
      (map_mul s.onGlobal.toAlgHom _ _).symm)
  have h₁ : a + b * 0 = 0 := congrArg ThetaPair.const h'
  have h₂ : (0 : D.functions ⊤) + (0 * 0 + (D.functions ⊤).parity b * 1) = 0 :=
    congrArg ThetaPair.coeff h'
  rw [mul_zero, add_zero] at h₁
  rw [mul_zero, zero_add, zero_add, mul_one] at h₂
  exact ⟨h₁, (map_eq_zero_iff _ (D.functions ⊤).parity.injective).1 h₂⟩

/-- An isometry maps the core to itself if and only if its time shift and its odd translation
vanish. -/
theorem exists_move_comp_incl_iff : (∃ k : Hom (line q W).core (line q W).core,
    (move g).comp (line q W).incl = (line q W).incl.comp k) ↔ g.shift = 0 ∧ g.translation = 0 := by
  refine (exists_eq_incl_comp_iff _).trans
    ((onGlobal_time_move_comp_incl g).congr_left.trans ⟨fun h => ?_, fun ⟨h₁, h₂⟩ => ?_⟩)
  · obtain ⟨h₁, h₂⟩ := eq_zero_of_core h
    refine ⟨h₁, ?_⟩
    rw [← mul_one g.translation, ← g.oddIsometry.sign_mul_sign, ← mul_assoc, h₂, zero_mul]
  · rw [h₁, h₂, zero_mul, map_zero, zero_mul, add_zero]

/-- An isometry of the line whose time shift and odd translation vanish is a map of the object. -/
theorem isMap_move (h : g.shift = 0) (hg : g.translation = 0) :
    LineObject.IsMap (.id _) (line q W) (line q W) (.ofHom (move g)) := by
  have ht (x : overOpens W) : lineTime (move g x) = lineTime x :=
    (lineTime_move g x).trans ((congrArg (· + lineTime x) ((congrArg _ h).trans
      (map_zero _))).trans (zero_add _))
  obtain ⟨k, hk⟩ := exists_move_comp_incl_iff.2 ⟨h, hg⟩
  refine ⟨(moveIsometry g).isIsometry, ⟨fun _ => trivial, k, ?_⟩, ?_, ?_⟩
  · exact (congrArg (move g).comp
      (incl_comp_lift (line q W).incl (U := ⊤) fun _ => trivial)).trans hk
  · rintro _ ⟨x, hx, rfl⟩
    exact (show 0 < lineTime (W := W) x.1 from hx).trans_eq (ht x.1).symm
  · rintro _ ⟨x, hx, rfl⟩
    exact (ht x.1).trans_lt (show lineTime (W := W) x.1 < 0 from hx)

/-- An isometry of the line is a map of the object if and only if its time shift and its odd
translation vanish. -/
theorem exists_map_move_iff :
    (∃ (φ : LineObject.Map (.id _) (line q W) (line q W)) (h : _),
      φ.germ = Quot.mk _ ⟨.ofHom (move g), h⟩) ↔ g.shift = 0 ∧ g.translation = 0 := by
  refine ⟨fun ⟨φ, h, e⟩ => ?_, fun h => ?_⟩
  · obtain ⟨χ, e', -, ⟨hd, k, hk⟩, -⟩ := φ.exists_isMap
    obtain ⟨U, h₁, h₂, hU, eU⟩ := Germ.mk_eq_mk_iff.1 (e.symm.trans e')
    refine exists_move_comp_incl_iff.1 ⟨k, ?_⟩
    have hl : ∀ y, (line q W).incl y ∈ U := fun y => hU ⟨y, rfl⟩
    have e₁ : ((LocalHom.ofHom (move g)).map.comp ((line q W).total.inclusion h₁)).comp
        ((line q W).incl.lift hl) = (move g).comp (line q W).incl :=
      (Hom.comp_assoc _ _ _).trans ((congrArg ((move g).comp ((line q W).total.incl ⊤)).comp
        (inclusion_comp_lift _ _ _)).trans ((Hom.comp_assoc _ _ _).trans (congrArg (move g).comp
          (incl_comp_lift _ _))))
    exact e₁.symm.trans ((congrArg (Hom.comp · ((line q W).incl.lift hl)) eU).trans
      ((Hom.comp_assoc _ _ _).trans ((congrArg χ.1.map.comp (inclusion_comp_lift _ _ _)).trans hk)))
  · have hm := isMap_move h.1 h.2
    exact ⟨⟨Quot.mk _ ⟨_, hm.mapsTo⟩, _, rfl, hm⟩, hm.mapsTo, rfl⟩

/-- An interval is isomorphic, with the identity at the outgoing end, to the identity bordism if and
only if the time shift and the odd translation of its isometry vanish. -/
theorem exists_map_refl_iff (h : ∀ s, 0 ≤ domainValue g.shift s) :
    (∃ φ : LineBordism.Map (.id _) (interval h) (line q W).refl, φ.onTarget = .id _) ↔
      g.shift = 0 ∧ g.translation = 0 := by
  refine ⟨fun ⟨⟨a, ha, b, b', e₁, e₂⟩, e⟩ => ?_, fun ⟨h', hg⟩ => ?_⟩
  · subst e
    obtain ⟨c, rfl⟩ := eq_mk_of_comp_outgoing h ha (line q W).isIsometry_id _
      (e₂.symm.trans (Germ.comp_id _))
    obtain ⟨χ, e', -⟩ := b.exists_isMap
    have k : χ.1.AgreeNear (range (line q W).incl) (.ofHom (move g)) := by
      have k₁ := Germ.mk_eq_mk_iff.1 ((congrArg (line q W).refl.incoming.comp
        e').symm.trans e₁)
      have k₂ := Germ.mk_eq_mk_iff.1
        (Germ.ofSubset_comp_mk (LineBordism.core_refl (line q W)).superset χ)
      exact k₂.symm.trans (k₁.trans (agreeNear_ofHom_comp (g := .id _) rfl _))
    exact exists_map_move_iff.1 ⟨b, ⟨fun _ _ => trivial, k.symm.image_subset.trans χ.2.2⟩,
      e'.trans (Quot.sound k)⟩
  · have hm := isMap_move h' hg
    exact ⟨{
      onFamily := Quot.mk _ ⟨.ofHom (.id _), fun _ _ => trivial, by
        rw [LineBordism.core_refl]
        rintro _ ⟨y, hy, rfl⟩
        have hy := (mem_core_interval h).1 hy
        refine range_incl_line.superset ((hy.2.trans_eq ?_).antisymm hy.1)
        exact (congrArg _ h').trans (map_zero _)⟩
      isIsometric := ⟨_, rfl, (line q W).isIsometry_id⟩
      onSource := ⟨Quot.mk _ ⟨_, hm.mapsTo⟩, _, rfl, hm⟩
      onTarget := .id _
      incoming_comp := Quot.sound ((agreeNear_ofHom_comp (g := .id _) rfl _).trans
        (agreeNear_ofHom_comp (g := .id _) rfl _).symm)
      outgoing_comp := Quot.sound ((agreeNear_ofHom_comp (g := .id _) rfl _).trans
        (agreeNear_ofHom_comp (g := .id _) rfl _).symm) }, rfl⟩

/-- Isometric charts have, near each point, the same time up to a function of the parameters. -/
theorem LineChart.IsometricAt.exists_evalAt_time {M S : Supermanifold.{0}} {p : Hom M S}
    {c c' : LineChart M} {y : M.space} (h : c.IsometricAt p c' y) :
    ∃ (V : Opens S.space) (a : S.functions V) (U : Opens M.space) (h : U ≤ c.domain)
      (h' : U ≤ c'.domain) (hV : U ≤ Opens.comap p.toContinuousMap V), y ∈ U ∧ ∀ x (hx : x ∈ U),
        M.evalAt ⟨x, h' hx⟩ c'.coords.time =
          S.evalAt ⟨p x, hV hx⟩ a + M.evalAt ⟨x, h hx⟩ c.coords.time := by
  obtain ⟨V, g, U, h, h', hV, hy, e⟩ := h
  refine ⟨V, g.shift, U, h, h', hV, hy, fun x hx => ?_⟩
  refine (evalAt_restrict h' ⟨x, hx⟩ _).symm.trans ((congrArg (fun m : LinePoint _ =>
    M.evalAt ⟨x, hx⟩ m.time) e).trans ((evalAt_time_apply _ _ _).trans ?_))
  exact congrArg₂ (· + ·) (p.evalAt_pullTo hV g.shift ⟨x, hx⟩) (evalAt_restrict h ⟨x, hx⟩ _)

/-- The line has no map to the line with exchanged sides. -/
theorem isEmpty_map_reverse [Nonempty W] :
    IsEmpty (LineObject.Map (.id _) (line q W) (line q W).reverse) := by
  refine ⟨fun φ => ?_⟩
  obtain ⟨x, hx, -⟩ := exists_zero (q := q) (Classical.arbitrary W)
  obtain ⟨χ, -, hχ⟩ := φ.exists_isMap
  obtain ⟨V, a, U, h, h', hV, hxU, e⟩ := (hχ.1.2 _ rfl _ rfl ⟨x, χ.2.1 hx⟩ trivial
    trivial).exists_evalAt_time
  have key (z : χ.1.domain) (hz : z ∈ U) : lineTime (W := W) (χ.1.map z) =
      (superDomain p q W).evalAt ⟨(line q W).proj z.1, hV hz⟩ a + lineTime (W := W) z.1 := by
    refine Eq.trans ?_ ((e z hz).trans (congrArg (_ + ·) ?_))
    · exact ((evalAt_pullback (U := ⊤) χ.1.map _ ⟨z, trivial⟩).trans
        (evalAt_evenCoordinate _ _)).symm
    · exact (evalAt_pullback (U := ⊤) ((line q W).total.incl χ.1.domain) _ ⟨z, trivial⟩).trans
        (evalAt_evenCoordinate _ _)
  have e (t : ℝ) := (initialLast p).apply_symm_apply (initial (p := p) x.1, t)
  let k (t : ℝ) : overOpens W := ⟨(initialLast p).symm (initial x.1, t), mem_overOpens t _ x.2⟩
  have hk : Continuous k := Continuous.subtype_mk ((initialLast p).symm.continuous.comp
    (continuous_const.prodMk continuous_id)) _
  have hk₀ : k 0 = x := Subtype.ext ((initialLast p).symm_apply_eq.2
    (Prod.ext rfl (range_incl_line.subset hx).symm))
  obtain ⟨t, ht, z, hz, hzt⟩ := ((frequently_gt_nhds (0 : ℝ)).and_eventually
    (((subImage U).2.preimage hk).mem_nhds
      (show k 0 ∈ subImage U from ⟨⟨x, χ.2.1 hx⟩, hxU, hk₀.symm⟩))).exists
  have h₁ : lineTime (W := W) (χ.1.map z) < 0 := hχ.2.2.1 ⟨z, by
    change 0 < lineTime (W := W) z.1
    rw [hzt]
    exact ht.trans_eq (congrArg Prod.snd (e t)).symm, rfl⟩
  have h₂ : lineTime (W := W) (χ.1.map ⟨x, χ.2.1 hx⟩) = 0 :=
    range_incl_line.subset (χ.2.2 ⟨⟨x, χ.2.1 hx⟩, hx, rfl⟩)
  have h₃ {s s' : W} (hs : s ∈ V) (hs' : s' ∈ V) (h : s = s') :
      (superDomain p q W).evalAt ⟨s, hs⟩ a = (superDomain p q W).evalAt ⟨s', hs'⟩ a := by
    subst h
    rfl
  have h₄ : lineParam (W := W) z.1 = lineParam (W := W) x :=
    (congrArg lineParam hzt).trans (Subtype.ext (congrArg Prod.fst (e t) :))
  have h₅ : lineTime (W := W) z.1 = t := (congrArg lineTime hzt).trans (congrArg Prod.snd (e t))
  have h₆ : lineTime (W := W) x = 0 := range_incl_line.subset hx
  have h₇ := h₃ (hV hz) (hV hxU) ((proj_productLine _).trans (h₄.trans (proj_productLine x).symm))
  have h₈ : ∀ A B C D : ℝ, A + C < 0 → B + D = 0 → A = B → C = t → D = 0 → 0 < t → False := by
    intros
    linarith
  exact h₈ _ _ _ _ ((key _ hz).symm.trans_lt h₁) ((key _ hxU).symm.trans h₂) h₇ h₅ h₆ ht

end Supermanifold

end
