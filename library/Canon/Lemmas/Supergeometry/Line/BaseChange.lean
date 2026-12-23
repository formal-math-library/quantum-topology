import Canon.Lemmas.Supergeometry.Line.Cancel
import Canon.Lemmas.Supergeometry.Line.IntervalMaps
import Canon.Lemmas.Supergeometry.Line.PulledLine

/-!
# Base change of points and intervals

The maps `(s, t, θ) ↦ (f s, t, θ)` over a morphism `f` of superdomains are Cartesian: maps over a
composite `f ∘ k` factor through them.

## Main results

* `FurtherNotions.PulledLine.existsUnique_map_comp`: this for the point `t = 0`.
* `FurtherNotions.PulledLine.existsUnique_intervalMap_comp`: this for intervals.
-/

open TopologicalSpace Set Supermanifold Supermanifold.LineFamily
open SuperCommAlgebra (LinePoint LineIsometry)

noncomputable section

namespace FurtherNotions.PulledLine

variable {p q p' q' : ℕ} {W : Opens (EuclideanSpace ℝ (Fin p))}
  {W' : Opens (EuclideanSpace ℝ (Fin p'))} {S : Supermanifold.{0}}
  {f : Hom (superDomain p' q' W') (superDomain p q W)} {k : Hom S (superDomain p' q' W')}

variable (f) in
/-- The map of the lines keeps the coordinates of the line. -/
theorem coords_comp {T : Supermanifold.{0}} (l : Hom T (line q' W').total) :
    lineCoords.map ((isometry f).map.comp l).onGlobal = lineCoords.map l.onGlobal :=
  (congrArg (LinePoint.map · lineCoords) (GlobalCoords.onGlobal_comp_hom _ l)).trans
    (congrArg (LinePoint.map l.onGlobal) (((productCoords q W).coords_move (productCoords q' W') f
      1).trans ((congrArg (LineIsometry.apply · _) (LineIsometry.mapHom _).map_one).trans
        (LineIsometry.apply_one _))))

/-- An isometry to the line over a composite factors through the map of the lines. -/
theorem exists_comp_eq {Y : LineFamily S} {κ : LocalHom Y.total (line q W).total}
    (h : IsIsometry (f.comp k) Y (line q W).toLineFamily κ) :
    ∃ l : Hom (Y.total.sub κ.domain) (line q' W').total, (isometry f).map.comp l = κ.map ∧
      IsIsometry k Y (line q' W').toLineFamily ⟨κ.domain, l⟩ := by
  obtain ⟨l, ⟨h₁, h₂⟩, -⟩ := (productCoords q' W').existsUnique_hom
    (k.comp (Y.proj.comp (Y.total.incl κ.domain))) (lineCoords.map κ.map.onGlobal)
  refine ⟨l, (productCoords q W).hom_ext ((congrArg (Hom.comp · l) (isometry f).proj_comp).trans
    ((congrArg f.comp h₁).trans h.1.symm)) ((coords_comp f l).trans h₂), h₁, ?_⟩
  rintro c hc _ rfl y hy -
  have e₁ := (LineChart.coords_pullback_eq_iff (c := domainChart q' (overOpens W'))
    fun _ => trivial).2 h₂
  have e₂ := (LineChart.coords_pullback_eq_iff (c := domainChart q (overOpens W)) (g := κ.map)
    (m := lineCoords.map κ.map.onGlobal) fun _ => trivial).2 rfl
  have e : (domainChart q' (overOpens W')).pullback l =
      (domainChart q (overOpens W)).pullback κ.map :=
    Sigma.ext rfl (heq_of_eq (e₁.trans e₂.symm))
  exact e ▸ h.2 c hc _ rfl y hy trivial

section Germ

variable {A : Set (line q' W').total.space} {B : Set (line q W).total.space}
  (h : ∀ x ∈ A, (isometry f).map x ∈ B)

/-- The germ of the map of the lines. -/
def lineGerm : Germ A B :=
  Quot.mk _ ⟨.ofHom (isometry f).map, fun _ _ => trivial, by rintro _ ⟨x, hx, rfl⟩; exact h _ hx⟩

theorem comp_inclusion {M : Supermanifold.{0}} {κ : LocalHom M (line q' W').total}
    {U : Opens M.space} (h : U ≤ ((LocalHom.ofHom (isometry f).map).comp κ).domain)
    (h' : U ≤ κ.domain) : ((LocalHom.ofHom (isometry f).map).comp κ).map.comp (M.inclusion h) =
      (isometry f).map.comp (κ.map.comp (M.inclusion h')) :=
  (LocalHom.comp_map_comp_inclusion _ _ h h' fun _ => trivial).trans
    (congrArg (isometry f).map.comp (incl_comp_lift (κ.map.comp _) (U := ⊤) fun _ => trivial))

theorem lineGerm_comp_mk {M : Supermanifold.{0}} {C : Set M.space}
    {κ : {κ : LocalHom M (line q W).total // C ⊆ κ.domain ∧ κ.image C ⊆ B}}
    {l : Hom (M.sub κ.1.domain) (line q' W').total} (e : (isometry f).map.comp l = κ.1.map) (hl) :
    (lineGerm h).comp (Quot.mk _ ⟨⟨κ.1.domain, l⟩, hl⟩ : Germ C A) = Quot.mk _ κ :=
  Quot.sound ⟨κ.1.domain, fun _ hx => LocalHom.mem_domain_comp.2 ⟨hx, trivial⟩, le_rfl, κ.2.1,
    (comp_inclusion _ le_rfl).trans (congrArg (Hom.comp · _) e)⟩

/-- Germs of isometries over `k` are equal if their composites with that of the map of the lines
are. -/
theorem eq_of_lineGerm_comp {Y : LineFamily S} {C : Set Y.total.space} {ψ ψ' : Germ C A}
    (hψ : IsIsometricGerm k Y (line q' W').toLineFamily ψ)
    (hψ' : IsIsometricGerm k Y (line q' W').toLineFamily ψ')
    (e : (lineGerm h).comp ψ = (lineGerm h).comp ψ') : ψ = ψ' := by
  obtain ⟨κ, rfl, hκ⟩ := hψ
  obtain ⟨κ', rfl, hκ'⟩ := hψ'
  obtain ⟨U, hU, hU', hC, e⟩ := Germ.mk_eq_mk_iff.1 e
  have l : U ≤ κ.1.domain := fun x hx => (LocalHom.mem_domain_comp.1 (hU hx)).1
  have l' : U ≤ κ'.1.domain := fun x hx => (LocalHom.mem_domain_comp.1 (hU' hx)).1
  refine Quot.sound ⟨U, l, l', hC, (productCoords q' W').hom_ext ?_ ?_⟩
  · exact (congrArg (Hom.comp · (Y.total.inclusion l)) hκ.1).trans ((congrArg (k.comp <|
      Y.proj.comp ·) ((incl_comp_inclusion l).trans (incl_comp_inclusion l').symm)).trans
        (congrArg (Hom.comp · (Y.total.inclusion l')) hκ'.1).symm)
  · exact (coords_comp f _).symm.trans ((congrArg (fun m => lineCoords.map (Hom.onGlobal m))
      ((comp_inclusion hU l).symm.trans (e.trans (comp_inclusion hU' l')))).trans
        (coords_comp f _))

end Germ

theorem isometry_mem_core (x) (hx : x ∈ range (line q' W').incl) :
    (isometry f).map x ∈ range (line q W).incl :=
  range_incl_line.superset ((lineTime_isometry f x).trans (range_incl_line.subset hx))

/-- A map to the point `t = 0` over a composite `f ∘ k` factors through the map over `f`, in exactly
one way. -/
theorem existsUnique_map_comp {Y : LineObject S} (χ : LineObject.Map (f.comp k) Y (line q W)) :
    ∃! ψ : LineObject.Map k Y (line q' W'), (map f).comp ψ = χ := by
  obtain ⟨κ, e, hκ, ⟨h, j, hj⟩, h₁, h₂⟩ := χ.exists_isMap
  obtain ⟨l, hl, hl'⟩ := exists_comp_eq hκ
  have ht (x) : lineTime (l x) = lineTime (W := W) (κ.1.map x) :=
    (lineTime_isometry f _).symm.trans (congrArg (fun l : Hom _ (line q W).total =>
      lineTime (W := W) (l x)) hl)
  have hψ : LineObject.IsMap k Y (line q' W') ⟨κ.1.domain, l⟩ := by
    refine ⟨hl', ⟨h, (exists_eq_incl_comp_iff _).2 ?_⟩, ?_, ?_⟩
    · refine (congrArg LinePoint.time (coords_comp f _)).symm.trans ?_
      exact (congrArg (fun l : Hom _ _ => (l.comp _).onGlobal lineCoords.time) hl).trans
        ((exists_eq_incl_comp_iff _).1 ⟨j, hj⟩)
    · rintro _ ⟨x, hx, rfl⟩
      exact (show 0 < lineTime (W := W) (κ.1.map x) from h₁ ⟨x, hx, rfl⟩).trans_eq (ht x).symm
    · rintro _ ⟨x, hx, rfl⟩
      exact (ht x).trans_lt (show lineTime (W := W) (κ.1.map x) < 0 from h₂ ⟨x, hx, rfl⟩)
  have h' : (map f).comp ⟨Quot.mk _ ⟨_, hψ.mapsTo⟩, _, rfl, hψ⟩ = χ :=
    LineObject.Map.ext ((lineGerm_comp_mk isometry_mem_core hl hψ.mapsTo).trans e.symm)
  refine ⟨_, h', fun ψ h => LineObject.Map.ext ?_⟩
  obtain ⟨ω, e₁, e₂, -⟩ := ψ.exists_isMap
  exact eq_of_lineGerm_comp isometry_mem_core ⟨ω, e₁, e₂⟩ ⟨_, rfl, hl'⟩
    (congrArg LineObject.Map.germ (h.trans h'.symm))

variable {g : LineIsometry ((superDomain p q W).functions ⊤)}
  (h : ∀ s, 0 ≤ domainValue g.shift s) (h' : ∀ s, 0 ≤ domainValue (g.map f.onGlobal).shift s)

theorem isometry_mem_core_interval (x : overOpens W') :
    (isometry f).map x ∈ (interval h).core ↔ x ∈ (interval h').core := by
  refine (mem_core_interval h).trans (Iff.trans ?_ (mem_core_interval h').symm)
  have hp : lineParam ((isometry f).map x) = f (lineParam x) :=
    (proj_productLine (q := q) _).symm.trans (((productCoords q W).proj_move
      (productCoords q' W') f 1 x).trans (congrArg f (proj_productLine x)))
  rw [lineTime_isometry, hp]
  exact and_congr_right fun _ =>
    (congrArg (lineTime x ≤ ·) (evalAt_onGlobal f g.shift _).symm).to_iff

theorem move_comp_isometry :
    (move g).comp (isometry f).map = (isometry f).map.comp (move (g.map f.onGlobal)) := by
  refine ((productCoords q W).move_comp_move _ _ _ _ _ _).trans (Eq.trans ?_
    ((productCoords q W).move_comp_move _ _ _ _ _ _).symm)
  rw [mul_one]
  exact congrArg ((productCoords q W).move _ f) ((one_mul _).symm.trans
    (congrArg (· * _) (LineIsometry.mapHom _).map_one.symm))

/-- The map `(s, t, θ) ↦ (f s, t, θ)` of an interval that is pulled back. -/
def intervalMap : LineBordism.Map f (interval h') (interval h) where
  onFamily := lineGerm fun x => (isometry_mem_core_interval h h' x).2
  isIsometric := ⟨_, rfl, (isometry f).isIsometry⟩
  onSource := map f
  onTarget := map f
  incoming_comp := Quot.sound ((agreeNear_ofHom_comp move_comp_isometry _).trans
    (agreeNear_ofHom_comp rfl _).symm)
  outgoing_comp := Quot.sound ((agreeNear_ofHom_comp (k := (isometry f).map) rfl _).trans
    (agreeNear_ofHom_comp rfl _).symm)

/-- A germ to the line is compatible with the map of an object if its composite with the germ of the
map of the lines is. -/
theorem comp_germ_eq {Y : LineObject S} {M : LineFamily S} {C : Set M.total.space}
    {A : Set (line q' W').total.space} {B : Set (line q W).total.space}
    (h : ∀ x ∈ A, (isometry f).map x ∈ B) {ψ : Germ C A}
    (hψ : IsIsometricGerm k M (line q' W').toLineFamily ψ) {i : Germ (range Y.incl) C}
    (hi : IsIsometricGerm (.id S) Y.toLineFamily M i) {j' : Germ (range (line q' W').incl) A}
    (hj : IsIsometricGerm (.id _) (line q' W').toLineFamily (line q' W').toLineFamily j')
    {j : Germ (range (line q W).incl) B} (e : j.comp (map f).germ = (lineGerm h).comp j')
    {ω : LineObject.Map k Y (line q' W')} {χ : LineObject.Map (f.comp k) Y (line q W)}
    (hω : (map f).comp ω = χ) {χ' : Germ C B} (hψ' : (lineGerm h).comp ψ = χ')
    (e' : j.comp χ.germ = χ'.comp i) : j'.comp ω.germ = ψ.comp i := by
  subst hω hψ'
  obtain ⟨ζ, e₁, e₂, -⟩ := ω.exists_isMap
  refine eq_of_lineGerm_comp h (hj.comp ⟨ζ, e₁, e₂⟩) (hψ.comp hi) ?_
  rw [← Germ.comp_assoc, ← e, ← Germ.comp_assoc, ← e', Germ.comp_assoc]
  rfl

variable {h h'}

/-- A map to an interval over a composite `f ∘ k` factors through the interval that is pulled back
along `f`, in exactly one way. -/
theorem existsUnique_intervalMap_comp {Y₀ Y₁ : LineObject S} {B : LineBordism Y₀ Y₁}
    (χ : LineBordism.Map (f.comp k) B (interval h)) :
    ∃! ψ : LineBordism.Map k B (interval h'), (intervalMap h h').comp ψ = χ := by
  have hc (x) (hx : x ∈ (interval h').core) : (isometry f).map x ∈ (interval h).core :=
    (isometry_mem_core_interval h h' x).2 hx
  obtain ⟨κ, e, hκ⟩ := χ.isIsometric
  obtain ⟨l, hl, hl'⟩ := exists_comp_eq hκ
  have hB : B.core ⊆ LocalHom.domain ⟨κ.1.domain, l⟩ ∧
      LocalHom.image ⟨κ.1.domain, l⟩ B.core ⊆ (interval h').core := by
    refine ⟨κ.2.1, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (isometry_mem_core_interval h h' _).1 ((congrArg (fun m : Hom _ (line q W).total =>
      m x ∈ (interval h).core) hl).mpr (κ.2.2 ⟨x, hx, rfl⟩))
  have hψ : IsIsometricGerm k B.family (line q' W').toLineFamily
      (Quot.mk _ ⟨⟨κ.1.domain, l⟩, hB⟩ : Germ B.core (interval h').core) := ⟨_, rfl, hl'⟩
  have e₁ : (lineGerm hc).comp (Quot.mk _ ⟨⟨κ.1.domain, l⟩, hB⟩ : Germ B.core _) = χ.onFamily :=
    (lineGerm_comp_mk hc hl hB).trans e.symm
  obtain ⟨ω₀, h₀, -⟩ := existsUnique_map_comp χ.onSource
  obtain ⟨ω₁, h₁, -⟩ := existsUnique_map_comp χ.onTarget
  have i₀ := comp_germ_eq hc hψ (i := B.incoming) ⟨_, rfl, B.isIsometry_source⟩
    (j' := (interval h').incoming) ⟨_, rfl, (interval h').isIsometry_source⟩
      (intervalMap h h').incoming_comp h₀ e₁ χ.incoming_comp
  have i₁ := comp_germ_eq hc hψ (i := B.outgoing) ⟨_, rfl, B.isIsometry_target⟩
    (j' := (interval h').outgoing) ⟨_, rfl, (interval h').isIsometry_target⟩
      (intervalMap h h').outgoing_comp h₁ e₁ χ.outgoing_comp
  refine ⟨⟨_, hψ, ω₀, ω₁, i₀, i₁⟩, LineBordism.Map.ext_onFamily e₁, fun ψ' e' => ?_⟩
  exact LineBordism.Map.ext_onFamily (eq_of_lineGerm_comp hc ψ'.isIsometric hψ
    ((congrArg LineBordism.Map.onFamily e').trans e₁.symm))

end FurtherNotions.PulledLine

end
