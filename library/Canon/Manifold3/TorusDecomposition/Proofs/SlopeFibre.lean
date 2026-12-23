/-
Loops that are fibres up to powers, in pieces of a cut manifold.
-/
import Canon.Manifold3.TorusDecomposition.Proofs.LoopClass
import Canon.Lemmas.NormalSurfaces.TorusFamily.BoundaryFibres
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.RimNullhomotopic

/-!
# Loops that are fibres up to powers

Any two fibres of a fibration have corresponding powers along every path, so loops that are
fibres up to powers have corresponding powers too.  A fibre of a piece has infinite order.  Hence
such loops in one incompressible torus have one slope, those in the boundary have the slope of
the fibration, and an essential annulus between two of them has a fibre-like core unless its
piece is virtually boundary.

## Main results

* `NormalSurfaces.TorusUniqueness.exists_zpow_eq_zpow_of_isFibreLike`
* `NormalSurfaces.TorusUniqueness.isFibreLike_or_isVirtuallyBoundary`
* `NormalSurfaces.TorusUniqueness.hasSlope_of_isFibreLike`
* `NormalSurfaces.TorusUniqueness.homotopic_or_of_isFibreLike`
* `NormalSurfaces.TorusUniqueness.hasSlope_or_isVirtuallyBoundary`

This file contains auxiliary lemmas only.
-/

open Set Function Topology Canon FundamentalGroup
open scoped unitInterval

noncomputable section

namespace NormalSurfaces.TorusUniqueness

variable {X : Type} [TopologicalSpace X] {S : Manifold3.SeifertFibration X}

/-- A loop that is a fibre up to powers has a power that a path carries to a power of a fibre. -/
theorem IsFibreLike.exists_path {γ : C(Circle, X)} (h : IsFibreLike S γ) :
    ∃ (g : C(Circle, X)) (δ : Path (γ 1) (g 1)) (m n : ℤ), m ≠ 0 ∧ n ≠ 0 ∧ Injective g ∧
      range g ∈ S.fibres.classes ∧ range g ⊆ Canon.manifoldBoundary 3 X ∧
        fundamentalGroupMulEquivOfPath δ (curveClass γ ^ m) = curveClass g ^ n := by
  obtain ⟨g, m, n, hm, hn, hg, hfib, hb, hH⟩ := h
  obtain ⟨δ, hδ⟩ := exists_path_of_homotopic (f := γ.comp (circlePower m))
    (f' := g.comp (circlePower n)) (x := γ 1) (x' := g 1)
    (congrArg γ (one_zpow m : (1 : Circle) ^ m = 1))
    (congrArg g (one_zpow n : (1 : Circle) ^ n = 1)) hH
  rw [mapOfEq_comp_circlePower, mapOfEq_comp_circlePower] at hδ
  exact ⟨g, δ, m, n, hm, hn, hg, hfib, hb, hδ⟩

/-- A loop with a power that a path carries to a power of a fibre is a fibre up to powers. -/
theorem IsFibreLike.of_path {γ g : C(Circle, X)} (hg : Injective g)
    (hfib : range g ∈ S.fibres.classes) (hb : range g ⊆ Canon.manifoldBoundary 3 X)
    (δ : Path (γ 1) (g 1)) {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0)
    (h : fundamentalGroupMulEquivOfPath δ (curveClass γ ^ m) = curveClass g ^ n) :
    IsFibreLike S γ := by
  refine ⟨g, m, n, hm, hn, hg, hfib, hb, homotopic_of_mulEquivOfPath
    (f := γ.comp (circlePower m)) (f' := g.comp (circlePower n))
    (congrArg γ (one_zpow m : (1 : Circle) ^ m = 1))
    (congrArg g (one_zpow n : (1 : Circle) ^ n = 1)) δ ?_⟩
  rw [mapOfEq_comp_circlePower, mapOfEq_comp_circlePower]
  exact h

/-- A fibre in the boundary is a fibre up to powers. -/
theorem isFibreLike_fibre {g : C(Circle, X)} (hg : Injective g)
    (hfib : range g ∈ S.fibres.classes) (hb : range g ⊆ Canon.manifoldBoundary 3 X) :
    IsFibreLike S g :=
  ⟨g, 1, 1, one_ne_zero, one_ne_zero, hg, hfib, hb, .refl _⟩

/-- Loops that are fibres up to powers have powers that any path carries to one another. -/
theorem exists_zpow_eq_zpow_of_isFibreLike [T2Space X] [LocallyPathConnectedSpace X]
    {γ γ' : C(Circle, X)} (h : IsFibreLike S γ) (h' : IsFibreLike S γ')
    (l : Path (γ 1) (γ' 1)) : ∃ m n : ℤ, m ≠ 0 ∧ n ≠ 0 ∧
      fundamentalGroupMulEquivOfPath l (curveClass γ ^ m) = curveClass γ' ^ n := by
  obtain ⟨g, δ, m, n, hm, hn, hg, hfib, -, hδ⟩ := h.exists_path
  obtain ⟨g', δ', m', n', hm', hn', hg', hfib', -, hδ'⟩ := h'.exists_path
  obtain ⟨p, q, hp, hq, hpq⟩ := TorusFamily.exists_zpow_fibre_eq_zpow_fibre hg hfib hg' hfib'
    (δ.symm.trans (l.trans δ'))
  rw [← SeifertClass.mapOfEq_rfl, ← SeifertClass.mapOfEq_rfl, ← curveClass_eq_mapOfEq,
    ← curveClass_eq_mapOfEq] at hpq
  refine ⟨m * (p * n'), m' * (n * q), mul_ne_zero hm (mul_ne_zero hp hn'),
    mul_ne_zero hm' (mul_ne_zero hn hq), (fundamentalGroupMulEquivOfPath δ').injective ?_⟩
  calc fundamentalGroupMulEquivOfPath δ'
        (fundamentalGroupMulEquivOfPath l (curveClass γ ^ (m * (p * n'))))
      = fundamentalGroupMulEquivOfPath (δ.symm.trans (l.trans δ'))
          (fundamentalGroupMulEquivOfPath δ (curveClass γ ^ (m * (p * n')))) := by
        rw [fundamentalGroupMulEquivOfPath_trans, fundamentalGroupMulEquivOfPath_symm_apply,
          fundamentalGroupMulEquivOfPath_trans]
    _ = (curveClass g' : FundamentalGroup X (g' 1)) ^ (n' * (n * q)) := by
        rw [zpow_mul, map_zpow, hδ, ← zpow_mul, show n * (p * n') = p * (n * n') by ring,
          zpow_mul, map_zpow, hpq, ← zpow_mul]
        congr 1
        ring
    _ = fundamentalGroupMulEquivOfPath δ' (curveClass γ' ^ (m' * (n * q))) := by
        rw [zpow_mul _ m', map_zpow, hδ', ← zpow_mul]

/-- A loop with a power that a path carries to a power of a loop that is a fibre up to powers is
one as well. -/
theorem IsFibreLike.of_zpow_eq {γ γ' : C(Circle, X)}
    (h' : IsFibreLike S γ') (l : Path (γ 1) (γ' 1)) {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0)
    (h : fundamentalGroupMulEquivOfPath l (curveClass γ ^ m) = curveClass γ' ^ n) :
    IsFibreLike S γ := by
  obtain ⟨g, δ, m', n', hm', hn', hg, hfib, hb, hδ⟩ := h'.exists_path
  refine .of_path hg hfib hb (l.trans δ) (mul_ne_zero hm hm') (mul_ne_zero hn' hn) ?_
  rw [fundamentalGroupMulEquivOfPath_trans, zpow_mul, map_zpow, h, ← zpow_mul, mul_comm n,
    zpow_mul, map_zpow, hδ, ← zpow_mul]

variable (hX : IsToralPiece X)
include hX

/-- Coordinates of a boundary torus of a piece in which the fibres are the circles `{u} × S¹`. -/
theorem exists_torus_fibres (S : Manifold3.SeifertFibration X) {x : X}
    (hx : x ∈ Canon.manifoldBoundary 3 X) :
    ∃ (h : Circle × Circle ≃ₜ connectedComponentIn (Canon.manifoldBoundary 3 X) x),
      (∀ a b, S.fibres.r (h a : X) (h b) ↔ a.1 = b.1) ∧
      (∀ a, ∀ z, S.fibres.r (h a : X) z →
        z ∈ connectedComponentIn (Canon.manifoldBoundary 3 X) x) ∧
      ∀ a, Injective (FundamentalGroup.map
        ((⟨Subtype.val, continuous_subtype_val⟩ :
          C(connectedComponentIn (Canon.manifoldBoundary 3 X) x, X)).comp
            ⟨h, h.continuous⟩) a) := by
  have := hX.compactSpace
  have hbe : TopManifold.boundary 3 X = Canon.manifoldBoundary 3 X :=
    TopManifold.boundary_eq_other_of_other hX.isIrreducible.1
  have hfib : ∀ (y z : X), y ∈ connectedComponentIn (Canon.manifoldBoundary 3 X) x →
      S.fibres.r z y → z ∈ connectedComponentIn (Canon.manifoldBoundary 3 X) x := by
    rw [← hbe]
    exact fun y z hy hzy => TorusFamily.mem_connectedComponentIn_boundary_of_rel S hy hzy
  have hex : ∃ h : Circle × Circle ≃ₜ connectedComponentIn (Canon.manifoldBoundary 3 X) x,
      ∀ a b, S.fibres.r (h a : X) (h b) ↔ a.1 = b.1 := by
    rw [← hbe] at hx ⊢
    exact TorusFamily.exists_homeomorph_fibres S hx (hbe ▸ hX.nonempty_torus x (hbe ▸ hx))
  obtain ⟨h, hh⟩ := hex
  refine ⟨h, hh, fun a z hz => hfib _ z (h a).2 (S.fibres.symm hz), fun a u v huv => ?_⟩
  rw [map_comp_apply, map_comp_apply] at huv
  exact (bijective_fundamentalGroup_map_homeomorph h a).1
    (hX.isPi1Injective.connectedComponentIn x (h a) huv)

/-- Every boundary torus of a piece holds a parametrised fibre. -/
theorem exists_fibre_component (S : Manifold3.SeifertFibration X) {x : X}
    (hx : x ∈ Canon.manifoldBoundary 3 X) :
    ∃ g : C(Circle, X), Injective g ∧ range g ∈ S.fibres.classes ∧
      ∀ z, g z ∈ connectedComponentIn (Canon.manifoldBoundary 3 X) x := by
  obtain ⟨t, ht, hsat, -⟩ := exists_torus_fibres hX S hx
  let l : C(Circle, X) := ⟨fun z => t (1, z), by fun_prop⟩
  refine ⟨l, fun z w h => congrArg Prod.snd (t.injective (Subtype.ext h)),
    ⟨l 1, Set.ext fun y => ⟨?_, fun hy => ?_⟩⟩, fun z => (t (1, z)).2⟩
  · rintro ⟨z, rfl⟩
    exact (ht _ _).2 rfl
  · have hyc := hsat (1, 1) y (S.fibres.symm hy)
    have h1 := (ht (t.symm ⟨y, hyc⟩) (1, 1)).1 (by rw [t.apply_symm_apply]; exact hy)
    refine ⟨(t.symm ⟨y, hyc⟩).2, ?_⟩
    show (t (1, _) : X) = y
    rw [show ((1 : Circle), (t.symm ⟨y, hyc⟩).2) = t.symm ⟨y, hyc⟩ from Prod.ext h1.symm rfl,
      t.apply_symm_apply]

/-- A fibre in the boundary of a piece has infinite order. -/
theorem curveClass_fibre_zpow_ne_one {g : C(Circle, X)} (hg : Injective g)
    (hfib : range g ∈ S.fibres.classes) (hb : range g ⊆ Canon.manifoldBoundary 3 X) {k : ℤ}
    (hk : curveClass g ^ k = 1) : k = 0 := by
  obtain ⟨h, hh, -, hinj⟩ := exists_torus_fibres hX S (hb (mem_range_self 1))
  have hmem : ∀ z, g z ∈ connectedComponentIn (Canon.manifoldBoundary 3 X) (g 1) :=
    fun z => (isPreconnected_range g.continuous).subset_connectedComponentIn
      (mem_range_self 1) hb (mem_range_self z)
  let c : C(Circle, Circle × Circle) :=
    ⟨fun z => h.symm ⟨g z, hmem z⟩, h.symm.continuous.comp (g.continuous.subtype_mk _)⟩
  let J : C(Circle × Circle, X) := (⟨Subtype.val, continuous_subtype_val⟩ :
    C(connectedComponentIn (Canon.manifoldBoundary 3 X) (g 1), X)).comp ⟨h, h.continuous⟩
  have hgc : g = J.comp c := ContinuousMap.ext fun z =>
    (congrArg Subtype.val (h.apply_symm_apply ⟨g z, hmem z⟩)).symm
  have hfst : ∀ z w, (c z).1 = (c w).1 := fun z w => by
    obtain ⟨a, ha⟩ := hfib
    refine (hh _ _).1 ?_
    rw [show (h (c z) : X) = g z from congrArg Subtype.val (h.apply_symm_apply ⟨g z, hmem z⟩),
      show (h (c w) : X) = g w from congrArg Subtype.val (h.apply_symm_apply ⟨g w, hmem w⟩)]
    exact S.fibres.trans (show g z ∈ {u | S.fibres.r u a} from ha ▸ mem_range_self z)
      (S.fibres.symm (show g w ∈ {u | S.fibres.r u a} from ha ▸ mem_range_self w))
  let s : C(Circle, Circle) := (⟨Prod.snd, continuous_snd⟩ : C(Circle × Circle, Circle)).comp c
  have hs : Injective s := fun z w hzw => hg (by
    rw [hgc]
    exact congrArg J (Prod.ext (hfst z w) hzw))
  have hc1 : curveClass c ^ k = 1 := by
    have key : ∀ g' : C(Circle, X), g' = g → curveClass g' ^ k = 1 := by
      rintro _ rfl
      exact hk
    refine hinj (c 1) (Eq.trans ?_ (map_one _).symm)
    rw [map_zpow, ← curveClass_comp]
    exact key _ hgc.symm
  have hd := congrArg (fun u => Circle.fundamentalGroupEquiv (s 1)
    (FundamentalGroup.map (⟨Prod.snd, continuous_snd⟩ : C(Circle × Circle, Circle)) (c 1) u)) hc1
  simp only [map_zpow, map_one] at hd
  rw [← curveClass_comp, fundamentalGroupEquiv_curveClass, ← ofAdd_zsmul, ofAdd_eq_one,
    smul_eq_mul] at hd
  rcases Circle.degree_eq_one_or_neg_one_of_injective s hs with h1 | h1 <;> rw [h1] at hd <;> omega

/-- A loop that is a fibre up to powers has infinite order. -/
theorem IsFibreLike.curveClass_zpow_ne_one {γ : C(Circle, X)} (h : IsFibreLike S γ) {k : ℤ}
    (hk : curveClass γ ^ k = 1) : k = 0 := by
  obtain ⟨g, δ, m, n, -, hn, hg, hfib, hb, hδ⟩ := h.exists_path
  have h1 : curveClass g ^ (n * k) = 1 := by
    rw [zpow_mul, ← hδ, ← map_zpow, ← zpow_mul, mul_comm m k, zpow_mul, hk, one_zpow]
    exact map_one _
  exact (mul_eq_zero.1 (curveClass_fibre_zpow_ne_one hX hg hfib hb h1)).resolve_left hn

/-- If both rims of an essential annulus of `Q` lie in boundary tori with loops whose images are
fibres up to powers, then so is the image of the core, or `Q` is virtually boundary. -/
theorem isFibreLike_or_isVirtuallyBoundary (S : Manifold3.SeifertFibration X)
    {Q : Type} [TopologicalSpace Q] (hQ : IsToralPiece Q) (j : C(Q, X))
    (hj : ∀ q, Injective (FundamentalGroup.map j q))
    (a : C(Circle × I, Q)) (ha : IsEssentialAnnulus a)
    (hrim : ∀ e : I, (e = 0 ∨ e = 1) → ∃ l : C(Circle, Q),
      (∀ z, l z ∈ connectedComponentIn (Canon.manifoldBoundary 3 Q) (a (1, e))) ∧
        IsFibreLike S (j.comp l)) :
    IsFibreLike S (j.comp (a.comp (ContinuousMap.id Circle |>.prodMk (.const Circle 0)))) ∨
      IsVirtuallyBoundary Q := by
  have : T2Space X := S.isOrientableManifold.t2Space
  have := hX.isOrientableManifold.1.locallyPathConnectedSpace
  obtain ⟨l₀, hl₀, hf₀⟩ := hrim 0 (.inl rfl)
  obtain ⟨l₁, hl₁, hf₁⟩ := hrim 1 (.inr rfl)
  let ι : C(Canon.manifoldBoundary 3 Q, Q) := ⟨Subtype.val, continuous_subtype_val⟩
  have hpath : ∀ (e : I) (he : e = 0 ∨ e = 1) (l : C(Circle, Q)),
      (∀ z, l z ∈ connectedComponentIn (Canon.manifoldBoundary 3 Q) (a (1, e))) →
      ∃ (η : Path (l 1) (a (1, e))), ∀ k : ℤ,
        fundamentalGroupMulEquivOfPath η (curveClass l ^ k) ∈
          (FundamentalGroup.map ι ⟨a (1, e), (ha.mem_boundary_iff _).2 he⟩).range := by
    intro e he l hl
    let x : Canon.manifoldBoundary 3 Q := ⟨a (1, e), (ha.mem_boundary_iff _).2 he⟩
    let l' : C(Circle, Canon.manifoldBoundary 3 Q) :=
      ⟨fun z => ⟨l z, connectedComponentIn_subset _ _ (hl z)⟩, l.continuous.subtype_mk _⟩
    obtain ⟨t⟩ := hQ.nonempty_torus x x.2
    have : PathConnectedSpace (connectedComponentIn (Canon.manifoldBoundary 3 Q) (x : Q)) :=
      t.symm.surjective.pathConnectedSpace t.symm.continuous
    let η₀ : Path (⟨l 1, hl 1⟩ : connectedComponentIn (Canon.manifoldBoundary 3 Q) (x : Q))
      ⟨x, mem_connectedComponentIn x.2⟩ := PathConnectedSpace.somePath _ _
    let η : Path (l' 1) x :=
      η₀.map (f := inclusion (connectedComponentIn_subset _ _)) (continuous_inclusion _)
    refine ⟨η.map ι.continuous, fun k => ⟨fundamentalGroupMulEquivOfPath η
      (curveClass l' ^ k), ?_⟩⟩
    rw [map_fundamentalGroupMulEquivOfPath, map_zpow, ← curveClass_comp]
    rfl
  obtain ⟨η₀, hη₀⟩ := hpath 0 (.inl rfl) l₀ hl₀
  obtain ⟨η₁, hη₁⟩ := hpath 1 (.inr rfl) l₁ hl₁
  let arc : Path (a (1, 0)) (a (1, 1)) :=
    { toFun := fun t => a (1, t)
      continuous_toFun := a.continuous.comp (continuous_const.prodMk continuous_id)
      source' := rfl
      target' := rfl }
  obtain ⟨m, n, hm, hn, hmn⟩ := exists_zpow_eq_zpow_of_isFibreLike hf₀ hf₁
    ((η₀.trans (arc.trans η₁.symm)).map j.continuous)
  rw [curveClass_comp, curveClass_comp, ← map_zpow, ← map_zpow,
    ← map_fundamentalGroupMulEquivOfPath] at hmn
  have hQeq := hj _ hmn
  rw [fundamentalGroupMulEquivOfPath_trans, fundamentalGroupMulEquivOfPath_trans] at hQeq
  -- the class at the first rim
  let d : FundamentalGroup Q (a (1, 0)) := fundamentalGroupMulEquivOfPath η₀ (curveClass l₀)
  have hinf : ¬ IsOfFinOrder d := fun hd => by
    obtain ⟨k, hk, hdk⟩ := isOfFinOrder_iff_zpow_eq_one.1 hd
    refine hk (hf₀.curveClass_zpow_ne_one hX ?_)
    rw [← map_zpow, ← map_one (fundamentalGroupMulEquivOfPath η₀)] at hdk
    rw [curveClass_comp, ← map_zpow, (fundamentalGroupMulEquivOfPath η₀).injective hdk]
    exact map_one _
  have h1 : fundamentalGroupMulEquivOfPath arc (d ^ m) ∈
      (FundamentalGroup.map ι ⟨a (1, 1), (ha.mem_boundary_iff _).2 (.inr rfl)⟩).range := by
    have hs : ∀ y, fundamentalGroupMulEquivOfPath η₁
        (fundamentalGroupMulEquivOfPath η₁.symm y) = y := fun y => by
      simpa only [Path.symm_symm] using fundamentalGroupMulEquivOfPath_symm_apply η₁.symm y
    have h2 : fundamentalGroupMulEquivOfPath arc (d ^ m) =
        fundamentalGroupMulEquivOfPath η₁ (curveClass l₁ ^ n) := by
      rw [← hQeq, hs, ← map_zpow (fundamentalGroupMulEquivOfPath η₀)]
    exact h2 ▸ hη₁ n
  rcases commensurable_or_isVirtuallyBoundary hQ a ha d hinf
      ⟨1, one_ne_zero, by rw [zpow_one]; simpa [d] using hη₀ 1⟩
      ⟨m, hm, h1⟩ with hv | ⟨p, q, hp, hq, hpq⟩
  · exact .inr hv
  refine .inl (hf₀.of_zpow_eq (η₀.symm.map j.continuous) hp hq ?_)
  rw [curveClass_comp j (a.comp _), curveClass_comp j l₀, ← map_zpow, ← map_zpow]
  refine map_mulEquivOfPath_eq j ?_
  rw [show curveClass (a.comp (ContinuousMap.id Circle |>.prodMk (.const Circle 0))) ^ p = d ^ q
    from hpq, ← map_zpow, fundamentalGroupMulEquivOfPath_symm_apply]

/-- A loop of the boundary that is a fibre up to powers has the slope of the fibration. -/
theorem hasSlope_of_isFibreLike (S : Manifold3.SeifertFibration X) (γ : C(Circle, X))
    (hγ : Injective γ) (hb : ∀ z, γ z ∈ Canon.manifoldBoundary 3 X) (h : IsFibreLike S γ) :
    HasSlope S γ := by
  have : T2Space X := S.isOrientableManifold.t2Space
  have := hX.isOrientableManifold.1.locallyPathConnectedSpace
  obtain ⟨t, ht, hsat, hinj⟩ := exists_torus_fibres hX S (hb 1)
  have hmem : ∀ z, γ z ∈ connectedComponentIn (Canon.manifoldBoundary 3 X) (γ 1) := fun z =>
    (isPreconnected_range γ.continuous).subset_connectedComponentIn (mem_range_self 1)
      (range_subset_iff.2 hb) (mem_range_self z)
  let inc : C(connectedComponentIn (Canon.manifoldBoundary 3 X) (γ 1),
      Canon.manifoldBoundary 3 X) :=
    ⟨inclusion (connectedComponentIn_subset _ _), continuous_inclusion _⟩
  let J : C(Circle × Circle, X) := (⟨Subtype.val, continuous_subtype_val⟩ :
    C(connectedComponentIn (Canon.manifoldBoundary 3 X) (γ 1), X)).comp ⟨t, t.continuous⟩
  let c : C(Circle, Circle × Circle) :=
    ⟨fun z => t.symm ⟨γ z, hmem z⟩, t.symm.continuous.comp (γ.continuous.subtype_mk _)⟩
  have hγc : J.comp c = γ := ContinuousMap.ext fun z =>
    congrArg Subtype.val (t.apply_symm_apply ⟨γ z, hmem z⟩)
  let f : C(Circle, Circle × Circle) := ⟨fun z => ((c 1).1, z * (c 1).2), by fun_prop⟩
  have hf : Injective f := fun z w h => mul_right_cancel (congrArg Prod.snd h)
  have hJf : Injective (J.comp f) := Subtype.val_injective.comp (t.injective.comp hf)
  have hJfib : range (J.comp f) ∈ S.fibres.classes := by
    refine ⟨J (c 1), Set.ext fun y => ⟨?_, fun hy => ?_⟩⟩
    · rintro ⟨z, rfl⟩
      exact (ht _ _).2 rfl
    · have hyc := hsat (c 1) y (S.fibres.symm hy)
      have h1 := (ht (t.symm ⟨y, hyc⟩) (c 1)).1 (by rw [t.apply_symm_apply]; exact hy)
      refine ⟨(t.symm ⟨y, hyc⟩).2 * (c 1).2⁻¹, ?_⟩
      show (t ((c 1).1, _) : X) = y
      rw [inv_mul_cancel_right, ← h1, t.apply_symm_apply]
  have hJb : range (J.comp f) ⊆ Canon.manifoldBoundary 3 X := range_subset_iff.2 fun z =>
    connectedComponentIn_subset _ _ (t (f z)).2
  have hf1 : f 1 = c 1 := Prod.ext rfl (one_mul _)
  -- classes in the torus
  let A : FundamentalGroup (Circle × Circle) (c 1) := curveClass c
  let B : FundamentalGroup (Circle × Circle) (c 1) :=
    mapOfEq f hf1 (Circle.positiveGenerator 1)
  have hfl : IsFibreLike S (J.comp f) := isFibreLike_fibre hJf hJfib hJb
  obtain ⟨m, n, hm, hn, hmn⟩ := exists_zpow_eq_zpow_of_isFibreLike (γ := J.comp c) (hγc ▸ h) hfl
    ((Path.refl (J (c 1))).cast rfl (congrArg J hf1))
  have hAB : A ^ m = B ^ n := by
    refine hinj (c 1) ?_
    have key : ∀ (φ : C(Circle, X)) {x : X} (e : φ 1 = x) (u : FundamentalGroup X x),
        fundamentalGroupMulEquivOfPath ((Path.refl x).cast rfl e) u = curveClass φ ^ n →
          u = mapOfEq φ e (Circle.positiveGenerator 1) ^ n := by
      intro φ x e u huw
      subst e
      rw [← curveClass_eq_mapOfEq, ← huw]
      exact (fundamentalGroupMulEquivOfPath_refl u).symm
    have h1 := key (J.comp f) (congrArg J hf1) _ hmn
    rw [curveClass_comp] at h1
    rw [map_zpow, map_zpow]
    refine h1.trans (congrArg (· ^ n) ?_)
    rw [← SeifertClass.mapOfEq_rfl, SeifertClass.mapOfEq_mapOfEq J f hf1 rfl]
  have hA : A ≠ 1 := fun hA => hn (hfl.curveClass_zpow_ne_one hX (by
    have key : ∀ {v : Circle × Circle} (e : f 1 = v),
        mapOfEq f e (Circle.positiveGenerator 1) ^ n = 1 → curveClass f ^ n = 1 := by
      intro v e hv
      subst e
      rwa [curveClass_eq_mapOfEq]
    rw [curveClass_comp, ← map_zpow, key hf1 (by rw [← hAB, hA, one_zpow])]
    exact map_one _))
  have hfin : c.Homotopic f ∨ c.Homotopic (f.comp (circlePower (-1))) :=
    homotopic_vertical_or_of_zpow_eq c f (fun z w hzw => hγ (congrArg Subtype.val
      (t.symm.injective hzw))) (fun _ => rfl) hf1 hm hA hAB
  let i : C(Circle × Circle, Canon.manifoldBoundary 3 X) := inc.comp ⟨t, t.continuous⟩
  have hval : ∀ z, (i z : X) = J z := fun _ => rfl
  have hif : Injective (i.comp f) := fun z w hzw =>
    hJf (congrArg (fun p : Canon.manifoldBoundary 3 X => (p : X)) hzw)
  rcases hfin with hh | hh
  · exact ⟨i.comp c, i.comp f, fun z => congrFun (congrArg DFunLike.coe hγc) z,
      (ContinuousMap.Homotopic.refl i).comp hh, hif, hJfib⟩
  · refine ⟨i.comp c, (i.comp f).comp (circlePower (-1)),
      fun z => congrFun (congrArg DFunLike.coe hγc) z, (ContinuousMap.Homotopic.refl i).comp hh,
      hif.comp injective_circlePower_neg_one, ?_⟩
    rwa [show range (fun z => (((i.comp f).comp (circlePower (-1))) z : X)) = range (J.comp f) from
      (Canon.surjective_of_injective_circle (circlePower (-1)).continuous
        injective_circlePower_neg_one).range_comp (J.comp f)]

/-- Two loops of an inner torus that are fibres up to powers are homotopic there, up to
direction. -/
theorem homotopic_or_of_isFibreLike (S : Manifold3.SeifertFibration X) {F : Set X}
    (hF : IsInnerTorus F) (k k' : C(Circle, F)) (hk : Injective k) (hk' : Injective k')
    (h : IsFibreLike S ((⟨Subtype.val, continuous_subtype_val⟩ : C(F, X)).comp k))
    (h' : IsFibreLike S ((⟨Subtype.val, continuous_subtype_val⟩ : C(F, X)).comp k')) :
    k.Homotopic k' ∨ k.Homotopic (k'.comp (circlePower (-1))) := by
  have : T2Space X := S.isOrientableManifold.t2Space
  have := hX.isOrientableManifold.1.locallyPathConnectedSpace
  obtain ⟨⟨φ, hφ, -, hφF⟩, hFinj⟩ := hF
  let φ₀ : Circle × Circle → X := fun p => φ (p, 0)
  have hφ₀ : IsEmbedding φ₀ := hφ.isEmbedding.comp (isEmbedding_prodMkLeft 0)
  let t : Circle × Circle ≃ₜ F := hφ₀.toHomeomorph.trans (Homeomorph.setCongr hφF)
  let ι : C(F, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have : PathConnectedSpace F := t.surjective.pathConnectedSpace t.continuous
  let l : Path (k 1) (k' 1) := PathConnectedSpace.somePath _ _
  obtain ⟨m, n, hm, hn, hmn⟩ := exists_zpow_eq_zpow_of_isFibreLike h h' (l.map ι.continuous)
  rw [curveClass_comp, curveClass_comp, ← map_zpow, ← map_zpow,
    ← map_fundamentalGroupMulEquivOfPath] at hmn
  have hrel := hFinj (k' 1) hmn
  rw [map_zpow] at hrel
  let T : C(F, Circle × Circle) := t.symm
  have hT : ∀ x, Bijective (FundamentalGroup.map T x) := fun x =>
    bijective_fundamentalGroup_map_homeomorph t.symm x
  have hprim : ∀ (u : C(Circle, F)), Injective u → IsFibreLike S (ι.comp u) →
      ∀ (d : FundamentalGroup F (u 1)) (r : ℤ), d ^ r = curveClass u → r = 1 ∨ r = -1 := by
    intro u hu hu' d r hdr
    refine curveClass_torus_primitive (T.comp u) (t.symm.injective.comp hu) (fun h1 => ?_)
      (FundamentalGroup.map T (u 1) d) r ?_
    · rw [curveClass_comp, ← map_one (FundamentalGroup.map T (u 1))] at h1
      exact one_ne_zero (hu'.curveClass_zpow_ne_one hX (k := 1) (by
        rw [zpow_one, curveClass_comp, (hT _).1 h1]
        exact map_one _))
    · rw [← map_zpow, hdr, curveClass_comp]
  obtain ⟨f⟩ := nonempty_mulEquiv_torus (T (k' 1))
  let e : FundamentalGroup F (k' 1) ≃* Multiplicative (ℤ × ℤ) :=
    (MulEquiv.ofBijective _ (hT (k' 1))).trans f
  have ha : ∀ d, ∀ r : ℤ, d ^ r = fundamentalGroupMulEquivOfPath l (curveClass k) →
      r = 1 ∨ r = -1 := fun d r hd => hprim k hk h ((fundamentalGroupMulEquivOfPath l).symm d) r (by
      rw [← map_zpow, hd, MulEquiv.symm_apply_apply])
  rcases eq_or_inv_of_zpow_eq_zpow e ha (hprim k' hk' h') hm hrel with h1 | h1
  · refine .inl (homotopic_of_mulEquivOfPath rfl rfl l ?_)
    rw [← curveClass_eq_mapOfEq, ← curveClass_eq_mapOfEq, h1]
  · refine .inr (homotopic_of_mulEquivOfPath rfl (congrArg k' (one_zpow (-1))) l ?_)
    rw [← curveClass_eq_mapOfEq, mapOfEq_comp_circlePower, zpow_neg_one, h1]

/-- Every fibration of a piece has the slope of an essential annulus, unless the piece is
virtually boundary. -/
theorem hasSlope_or_isVirtuallyBoundary (S : Manifold3.SeifertFibration X)
    (a : C(Circle × I, X)) (ha : IsEssentialAnnulus a) :
    (HasSlope S (fun z => a (z, 0)) ∧ HasSlope S fun z => a (z, 1)) ∨
      IsVirtuallyBoundary X := by
  have : T2Space X := S.isOrientableManifold.t2Space
  have := hX.isOrientableManifold.1.locallyPathConnectedSpace
  have hrim : ∀ e : I, (e = 0 ∨ e = 1) → ∃ l : C(Circle, X),
      (∀ z, l z ∈ connectedComponentIn (Canon.manifoldBoundary 3 X) (a (1, e))) ∧
        IsFibreLike S ((ContinuousMap.id X).comp l) := fun e he => by
    obtain ⟨g, hg, hfib, hmem⟩ :=
      exists_fibre_component hX S ((ha.mem_boundary_iff (1, e)).2 he)
    exact ⟨g, hmem, isFibreLike_fibre hg hfib
      (range_subset_iff.2 fun z => connectedComponentIn_subset _ _ (hmem z))⟩
  rcases isFibreLike_or_isVirtuallyBoundary hX S hX (ContinuousMap.id X)
      (fun q u v h => by rwa [map_id_apply, map_id_apply] at h) a ha hrim with hf | hv
  swap
  · exact .inr hv
  obtain ⟨c, hc, hca⟩ := ha.exists_collar
  have hinj : ∀ e : I, Injective fun z => a (z, e) := fun e z w h => by
    have h' : c ((z, e), 0) = c ((w, e), 0) := by rw [hca, hca]; exact h
    exact congrArg (fun p => p.1.1) (hc.injective h')
  let r : I → C(Circle, X) := fun e =>
    a.comp (ContinuousMap.id Circle |>.prodMk (.const Circle e))
  have h0 : IsFibreLike S (r 0) := hf
  have h1 : IsFibreLike S (r 1) := by
    obtain ⟨g, m, n, hm, hn, hg, hfib, hb, hH⟩ := h0
    refine ⟨g, m, n, hm, hn, hg, hfib, hb, ContinuousMap.Homotopic.trans ?_ hH⟩
    refine ContinuousMap.Homotopic.comp ?_ (.refl _)
    exact ⟨{ toContinuousMap := ⟨fun p => a (p.2, σ p.1), by fun_prop⟩
             map_zero_left := fun z => by simp [r]
             map_one_left := fun z => by simp [r] }⟩
  exact .inl ⟨hasSlope_of_isFibreLike hX S (r 0) (hinj 0)
      (fun z => (ha.mem_boundary_iff (z, 0)).2 (.inl rfl)) h0,
    hasSlope_of_isFibreLike hX S (r 1) (hinj 1)
      (fun z => (ha.mem_boundary_iff (z, 1)).2 (.inr rfl)) h1⟩

end NormalSurfaces.TorusUniqueness

end
