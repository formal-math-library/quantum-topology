import Canon.Lemmas.Supergeometry.Germs
import Canon.Lemmas.Supergeometry.LineCharts

/-!
# Isometries between open subsets of families of super Euclidean lines

## Main definitions

* `Supermanifold.LineFamily.IsIsometry f Y' Y φ`: the morphism `φ` from an open subset of `Y'` to
  `Y` is an isometry over `f`.
* `Supermanifold.LineFamily.IsIsometricGerm f Y' Y φ`: the same for germs.

## Main results

* `Supermanifold.LineFamily.IsIsometry.comp`: isometries compose.
* `Supermanifold.LineFamily.IsIsometry.isOpenMap`: isometries over the identity of the parameters
  are open maps.
-/

open TopologicalSpace Set

noncomputable section

universe u

namespace Supermanifold

open SuperCommAlgebra (LinePoint LineIsometry)

variable {L M N S S' S'' : Supermanifold.{u}}

theorem Hom.evalAt_pullTo (f : Hom M N) {V : Opens N.space} {W : Opens M.space}
    (h : W ≤ Opens.comap f.toContinuousMap V) (b : N.functions V) (x : W) :
    M.evalAt x (f.pullTo h b) = N.evalAt ⟨f x.1, h x.2⟩ b :=
  (evalAt_restrict h x _).trans (evalAt_pullback f b _)

/-- Odd functions have the value zero. -/
theorem evalAt_of_odd {U : Opens M.space} {b : M.functions U}
    (hb : (M.functions U).parity b = -b) (x : U) : M.evalAt x b = 0 := by
  have h := congrArg (M.evalAt x) ((M.functions U).odd_comm b b hb)
  rw [hb, map_mul, map_mul, map_neg, neg_mul, self_eq_neg] at h
  exact mul_self_eq_zero.1 h

/-- The time of the image of a point of the line under an isometry, at a point of the space. -/
theorem evalAt_time_apply {U : Opens M.space} (g : LineIsometry (M.functions U))
    (m : LinePoint (M.functions U)) (x : U) :
    M.evalAt x (g.apply m).time = M.evalAt x g.shift + M.evalAt x m.time := by
  change M.evalAt x (g.shift + m.time + g.translation * _) = _
  rw [map_add, map_add, map_mul, evalAt_of_odd g.oddIsometry.parity_translation, zero_mul,
    add_zero]

/-- Morphisms to the domain of a chart with the same projection and coordinates are equal. -/
theorem LineChart.IsOpenEmbedding.hom_ext {p : Hom M S} {c : LineChart M} (hc : c.IsOpenEmbedding p)
    {k k' : Hom L M} (hk : ∀ t, k t ∈ c.domain) (hk' : ∀ t, k' t ∈ c.domain)
    (hp : p.comp k = p.comp k') (h : c.coords.map (k.pullTo (W := ⊤) fun t _ => hk t) =
      c.coords.map (k'.pullTo fun t _ => hk' t)) : k = k' := by
  have key (k : Hom L M) (hk : ∀ t, k t ∈ c.domain) : (c.pullback k).coords =
      (c.coords.map (k.pullTo (W := ⊤) fun t _ => hk t)).map (L.restrict le_top) :=
    LinePoint.ext ((L.restrict_restrict _ _ _).trans (L.restrict_refl _ _)).symm
      ((L.restrict_restrict _ _ _).trans (L.restrict_refl _ _)).symm
  refine (hc.2 L (p.comp k) (c.coords.map (k.pullTo (W := ⊤) fun t _ => hk t)) fun t =>
    ⟨⟨k t, hk t⟩, Prod.ext rfl (k.evalAt_pullTo _ _ t).symm⟩).unique ⟨hk, rfl, key k hk⟩
      ⟨hk', hp.symm, (key k' hk').trans (congrArg _ h.symm)⟩

namespace LineFamily

/-- A morphism from an open subset of the family `Y'` to the family `Y` is an isometry over the
morphism `f` of parameter spaces: it lies over `f`, and in charts it is, near each point, an
isometry of the line that depends on the parameters. -/
def IsIsometry (f : Hom S' S) (Y' : LineFamily S') (Y : LineFamily S)
    (φ : LocalHom Y'.total Y.total) : Prop :=
  let i := Y'.total.incl φ.domain
  Y.proj.comp φ.map = f.comp (Y'.proj.comp i) ∧
    ∀ c' ∈ Y'.atlas, ∀ c ∈ Y.atlas, ∀ y ∈ (c'.pullback i).domain, φ.map y ∈ c.domain →
      LineChart.IsometricAt (Y'.proj.comp i) (c'.pullback i) (c.pullback φ.map) y

theorem Isometry.isIsometry {f : Hom S' S} {Y' : LineFamily S'} {Y : LineFamily S}
    (φ : Isometry f Y' Y) : IsIsometry f Y' Y (.ofHom φ.map) :=
  ⟨congrArg (Hom.comp · (Y'.total.incl ⊤)) φ.proj_comp, fun c' hc' c hc y hy hy' =>
    (φ.isometricAt c' hc' c hc y.1 hy hy').map (p := Y'.proj) (f := .id S')
      (φ := Y'.total.incl ⊤) rfl⟩

theorem isIsometry_id (Y : LineFamily S) : IsIsometry (.id S) Y Y (.ofHom (.id Y.total)) :=
  Isometry.isIsometry (f := .id S) (Y' := Y) (Y := Y)
    ⟨.id _, rfl, fun c' hc' c hc y hy hy' => Y.isometricAt c' hc' c hc y hy hy'⟩

/-- The flip of a family, which changes the sign of odd functions: in charts it is the reflection of
the odd coordinate. -/
def flip (Y : LineFamily S) : Isometry (parityHom S) Y Y where
  map := parityHom Y.total
  proj_comp := comp_parityHom Y.proj
  isometricAt c' hc' c hc y hy hy' := by
    obtain ⟨V, g, W, h, h', hV, hyW, e⟩ := Y.isometricAt c' hc' c hc y hy hy'
    let r : LineIsometry (S.functions V) :=
      .reflection (-1) (by rw [map_neg, map_one]) (by rw [neg_mul_neg, one_mul])
    refine ⟨V, r * g, W, h, h', hV, hyW, ?_⟩
    rw [LineIsometry.map_mul, LineIsometry.apply_mul, ← e]
    refine LinePoint.ext ?_ ?_
    · refine (congrArg (Y.total.restrict h') c.coords.parity_time).trans ?_
      simp [r, LineIsometry.apply, LineIsometry.map, LineIsometry.reflection, LinePoint.map,
        SuperCommAlgebra.OddIsometry.map, LineIsometry.translation, LineIsometry.sign]
    · refine (congrArg (Y.total.restrict h') c.coords.parity_odd).trans ?_
      simp [r, LineIsometry.apply, LineIsometry.map, LineIsometry.reflection, LinePoint.map,
        SuperCommAlgebra.OddIsometry.map, LineIsometry.translation, LineIsometry.sign]

theorem IsIsometry.comp {f : Hom S' S} {f' : Hom S'' S'} {Y'' : LineFamily S''}
    {Y' : LineFamily S'} {Y : LineFamily S} {ψ : LocalHom Y'.total Y.total}
    {φ : LocalHom Y''.total Y'.total} (hψ : IsIsometry f Y' Y ψ) (hφ : IsIsometry f' Y'' Y' φ) :
    IsIsometry (f.comp f') Y'' Y (ψ.comp φ) := by
  have hd : (ψ.comp φ).domain ≤ φ.domain := fun x hx => (LocalHom.mem_domain_comp.1 hx).1
  let j := Y''.total.inclusion hd
  have hj : ∀ x, φ.map.comp j x ∈ ψ.domain := fun x => (LocalHom.mem_domain_comp.1 x.2).2
  let k := (φ.map.comp j).lift hj
  have hjk : (Y'.total.incl ψ.domain).comp k = φ.map.comp j := incl_comp_lift _ _
  have hi : (Y''.total.incl φ.domain).comp j = Y''.total.incl (ψ.comp φ).domain :=
    incl_comp_inclusion hd
  have hk : (Y'.proj.comp (Y'.total.incl ψ.domain)).comp k =
      f'.comp (Y''.proj.comp (Y''.total.incl (ψ.comp φ).domain)) := by
    rw [Hom.comp_assoc, hjk, ← Hom.comp_assoc, hφ.1, Hom.comp_assoc, Hom.comp_assoc, hi]
  refine ⟨?_, fun c'' hc'' c hc y hy hy' => ?_⟩
  · change Y.proj.comp (ψ.map.comp k) = _
    rw [← Hom.comp_assoc, hψ.1, Hom.comp_assoc, hk]
    rfl
  · obtain ⟨c', hc', hyc⟩ := Y'.exists_chart (φ.map (j y))
    have h₁ := (hφ.2 c'' hc'' c' hc' (j y) hy hyc).map (φ := j)
      (p' := Y''.proj.comp (Y''.total.incl (ψ.comp φ).domain)) (f := .id S'') (by
        rw [Hom.comp_assoc, hi]
        rfl)
    have h₂ := (hψ.2 c' hc' c hc (k y) hyc hy').map (φ := k) hk
    have e₁ : (c''.pullback (Y''.total.incl φ.domain)).pullback j =
        c''.pullback (Y''.total.incl (ψ.comp φ).domain) := congrArg c''.pullback hi
    have e₂ : (c'.pullback (Y'.total.incl ψ.domain)).pullback k = (c'.pullback φ.map).pullback j :=
      congrArg c'.pullback hjk
    rw [e₁] at h₁
    rw [e₂] at h₂
    exact h₁.trans h₂

/-- The germ `φ` is the germ of an isometry over `f`. -/
def IsIsometricGerm (f : Hom S' S) (Y' : LineFamily S') (Y : LineFamily S)
    {A : Set Y'.total.space} {B : Set Y.total.space} (φ : Germ A B) : Prop :=
  ∃ κ, φ = Quot.mk _ κ ∧ IsIsometry f Y' Y κ.1

theorem IsIsometricGerm.comp {f : Hom S' S} {f' : Hom S'' S'} {Y'' : LineFamily S''}
    {Y' : LineFamily S'} {Y : LineFamily S} {A : Set Y''.total.space} {B : Set Y'.total.space}
    {C : Set Y.total.space} {ψ : Germ B C} {φ : Germ A B} (hψ : IsIsometricGerm f Y' Y ψ)
    (hφ : IsIsometricGerm f' Y'' Y' φ) : IsIsometricGerm (f.comp f') Y'' Y (ψ.comp φ) := by
  obtain ⟨χ, rfl, hχ⟩ := hψ
  obtain ⟨ω, rfl, hω⟩ := hφ
  exact ⟨_, rfl, hχ.comp hω⟩

theorem IsIsometry.proj_apply {f : Hom S' S} {Y' : LineFamily S'} {Y : LineFamily S}
    {φ : LocalHom Y'.total Y.total} (h : IsIsometry f Y' Y φ) (y : φ.domain) :
    Y.proj (φ.map y) = f (Y'.proj y.1) :=
  congrArg (fun k : Hom (Y'.total.sub φ.domain) S => k y) h.1

/-- A germ of an isometry over `f` is a map over `f`. -/
theorem IsIsometricGerm.proj_toFun {f : Hom S' S} {Y' : LineFamily S'} {Y : LineFamily S}
    {A : Set Y'.total.space} {B : Set Y.total.space} {φ : Germ A B}
    (h : IsIsometricGerm f Y' Y φ) (x : A) : Y.proj (φ.toFun x) = f (Y'.proj x) := by
  obtain ⟨ψ, rfl, h⟩ := h
  exact h.proj_apply _

/-- An isometry over the identity of the parameters is an open map. -/
theorem IsIsometry.isOpenMap {Y' Y : LineFamily S} {φ : LocalHom Y'.total Y.total}
    (h : IsIsometry (.id S) Y' Y φ) : IsOpenMap φ.map := by
  refine IsOpenMap.of_nhds_le fun y N hN => ?_
  obtain ⟨c', hc', hyc'⟩ := Y'.exists_chart y.1
  obtain ⟨c, hc, hyc⟩ := Y.exists_chart (φ.map y)
  obtain ⟨V, g, W, h₁, h₂, hV, hy, e⟩ := h.2 c' hc' c hc y hyc' hyc
  -- on the part `U` of the domain of `c` over `V`, the time before the isometry
  let U : Opens Y.total.space := c.domain ⊓ Opens.comap Y.proj.toContinuousMap V
  let a : Y.total.functions U :=
    Y.total.restrict inf_le_left c.coords.time - Y.proj.pullTo inf_le_right g.shift
  have ha (x : U) : Y.total.evalAt x a = (c.position Y.proj ⟨x.1, x.2.1⟩).2 -
      S.evalAt ⟨Y.proj x.1, x.2.2⟩ g.shift := by
    rw [map_sub, evalAt_restrict, Hom.evalAt_pullTo]
    rfl
  have key (n : φ.domain) (hn : n ∈ W) (hn' : φ.map n ∈ U) :
      (Y.proj (φ.map n), Y.total.evalAt ⟨φ.map n, hn'⟩ a) =
        c'.position Y'.proj ⟨n.1, h₁ hn⟩ := by
    have hp : Y.proj (φ.map n) = Y'.proj n.1 := h.proj_apply n
    let M := Y'.total.sub φ.domain
    have e₀ : M.restrict h₂ (c.pullback φ.map).coords.time = _ := congrArg LinePoint.time e
    have e₁ := (evalAt_restrict (M := M) h₂ ⟨n, hn⟩ (c.pullback φ.map).coords.time).symm.trans
      (congrArg (M.evalAt (⟨n, hn⟩ : W)) e₀)
    have e₂ : M.evalAt (⟨n, hn⟩ : W) (((Y'.proj.comp
        (Y'.total.incl φ.domain)).pullTo hV) g.shift) = S.evalAt ⟨Y'.proj n.1, hV hn⟩ g.shift :=
      Hom.evalAt_pullTo _ hV g.shift ⟨n, hn⟩
    rw [evalAt_time_apply] at e₁
    have e₃ := (evalAt_pullback φ.map c.coords.time ⟨n, h₂ hn⟩).symm.trans
      (e₁.trans (congrArg₂ (· + ·) e₂ ((evalAt_restrict h₁ ⟨n, hn⟩ _).trans
        (evalAt_pullback (Y'.total.incl φ.domain) c'.coords.time ⟨n, h₁ hn⟩))))
    refine Prod.ext hp ((ha _).trans (sub_eq_of_eq_add ((e₃.trans (add_comm _ _)).trans ?_)))
    simp only [hp]
    rfl
  obtain ⟨P, hPN, hP, hyP⟩ := mem_nhds_iff.1 (Filter.inter_mem hN (W.2.mem_nhds hy))
  have hU (n : φ.domain) (hn : n ∈ W) : φ.map n ∈ U :=
    ⟨h₂ hn, (congrArg (· ∈ V) (h.proj_apply n)).mpr (hV hn)⟩
  let O : Set (S.space × ℝ) := c'.position Y'.proj '' (Subtype.val ⁻¹' (Subtype.val '' P))
  have hO : IsOpen O := (Y'.isOpenEmbedding c' hc').1.isOpenMap _
    ((φ.domain.2.isOpenMap_subtype_val _ hP).preimage continuous_subtype_val)
  have hQ : IsOpen {x : U | (Y.proj x.1, Y.total.evalAt x a) ∈ O} := hO.preimage
    ((Y.proj.toContinuousMap.continuous.comp continuous_subtype_val).prodMk (continuous_evalAt a))
  refine Filter.mem_of_superset ((U.2.isOpenMap_subtype_val _ hQ).mem_nhds
    ⟨⟨φ.map y, hU y hy⟩, ⟨⟨y.1, hyc'⟩, ⟨y, hyP, rfl⟩, (key y hy (hU y hy)).symm⟩, rfl⟩) ?_
  rintro _ ⟨x, ⟨⟨_, hn'⟩, ⟨n, hnP, rfl⟩, hx⟩, rfl⟩
  have hn := (hPN hnP).2
  have hxn := hx.symm.trans (key n hn (hU n hn)).symm
  have hxy : (⟨x.1, x.2.1⟩ : c.domain) = ⟨φ.map n, h₂ hn⟩ := by
    have hp : Y.proj x.1 = Y.proj (φ.map n) := congrArg Prod.fst hxn
    have hs : S.evalAt ⟨Y.proj x.1, x.2.2⟩ g.shift =
        S.evalAt ⟨Y.proj (φ.map n), (hU n hn).2⟩ g.shift := by
      simp only [hp]
    have e₁ := (ha x).symm.trans ((congrArg Prod.snd hxn).trans (ha ⟨φ.map n, hU n hn⟩))
    rw [hs] at e₁
    exact (Y.isOpenEmbedding c hc).1.injective (Prod.ext hp (sub_left_inj.1 e₁))
  exact (congrArg (fun z : c.domain => z.1 ∈ N) hxy).mpr (hPN hnP).1

end LineFamily

end Supermanifold

end
