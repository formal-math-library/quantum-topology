/-
The homology of two 4-manifolds glued along a null-homologous solid torus.
-/
import Canon.Lemmas.Knot.Solvable.SpliceGluedHomology

/-!
# The homology of the gluing of an infection

Two compact 4-manifolds `W₁` and `W₂` are glued along solid tori in their boundaries, of which
the first is null-homologous and the second carries the first homology.  Then `W₁` carries the
first homology of the glued space, `W₂` maps to zero there, the second homology is the sum of
those of the pieces and the boundary of the gluing is bijective on first homology into it.

Route: Mayer–Vietoris for the two pairs of collared pieces of the glued space and of its
boundary, and for the boundary of `W₁` cut along the torus.

## Main results

* `FarTopology.Rank.homology_of_infection`.
-/

open CategoryTheory AlgebraicTopology Function Set Metric Topology SingularHomology TopManifold
open scoped unitInterval

noncomputable section

namespace FarTopology.Rank

/-- The inner half of the closed unit solid torus deforms into its rim. -/
theorem deformsInto_rim :
    Set.DeformsInto {p : Circle × closedBall (0 : ℂ) 1 | 1 / 2 < ‖(p.2 : ℂ)‖}
      {p | ‖(p.2 : ℂ)‖ = 1} := by
  obtain ⟨H, h0, hQ, hT, h1⟩ := Set.deformsInto_inner
  have hmem : ∀ p : {p : Circle × closedBall (0 : ℂ) 1 | 1 / 2 < ‖(p.2 : ℂ)‖},
      ((p : Circle × closedBall (0 : ℂ) 1).2 : ℂ) ∈ {v : ℂ | 1 / 2 < ‖v‖ ∧ ‖v‖ ≤ 1} :=
    fun p => ⟨p.2, mem_closedBall_zero_iff.1 p.1.2.2⟩
  refine ⟨⟨fun q => (q.2.1.1, ⟨H (q.1, ⟨_, hmem q.2⟩), mem_closedBall_zero_iff.2 (hQ _).2⟩),
    by fun_prop⟩, fun x => Prod.ext rfl (Subtype.ext (h0 _)), fun q => (hQ _).1,
    fun t x hx => Prod.ext rfl (Subtype.ext (hT t _ hx)), fun x => h1 _⟩

/-- **The homology of the gluing of an infection.** -/
theorem homology_of_infection {M₁ M₂ M W₁ W₂ W : Type} [TopologicalSpace M₁]
    [TopologicalSpace M₂] [TopologicalSpace M] [TopologicalSpace W₁] [TopologicalSpace W₂]
    [TopologicalSpace W] [CompactSpace W₁] [CompactSpace W₂] [ConnectedSpace W₁]
    [ConnectedSpace W₂]
    (hW₁ : IsTopologicalManifold 4 W₁) (hW₂ : IsTopologicalManifold 4 W₂)
    {i₁ : C(M₁, W₁)} {i₂ : C(M₂, W₂)} (hi₁ : IsEmbedding i₁) (hi₂ : IsEmbedding i₂)
    (hb₁ : range i₁ = boundary 4 W₁) (hb₂ : range i₂ = boundary 4 W₂)
    (hiH₁ : Bijective ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ
        (ULift.{0} ℤ))).map (TopCat.ofHom i₁))))
    (hiH₂ : Bijective ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ
        (ULift.{0} ℤ))).map (TopCat.ofHom i₂))))
    {z₁ : C(Circle × ℂ, M₁)} {z₂ : C(Circle × ℂ, M₂)} (hz₁ : IsOpenEmbedding z₁)
    (hz₂ : IsOpenEmbedding z₂)
    (hH₁ : ∀ p, (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ
        (ULift.{0} ℤ))).map (TopCat.ofHom z₁)).hom p = 0)
    (hH₂ : Bijective ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ
        (ULift.{0} ℤ))).map (TopCat.ofHom z₂))))
    {a₁ : C(↥(z₁ '' {u | ‖u.2‖ < 1})ᶜ, M)} {a₂ : C(↥(z₂ '' {u | ‖u.2‖ < 1})ᶜ, M)}
    (ha₁ : IsClosedEmbedding a₁) (ha₂ : IsClosedEmbedding a₂)
    {c₂ : C(Circle, ↥(z₂ '' {u | ‖u.2‖ < 1})ᶜ)} (hc₂ : ∀ u, (c₂ u : M₂) = z₂ (u, 1))
    (hC₂ : Bijective ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ
        (ULift.{0} ℤ))).map (TopCat.ofHom c₂))))
    (hcov : range a₁ ∪ range a₂ = univ)
    (hmeet : ∀ x y, a₁ x = a₂ y ↔ ∃ u, ‖u.2‖ = 1 ∧ z₁ u = x.1 ∧ z₂ u = y.1)
    {e₁ : C(W₁, W)} {e₂ : C(W₂, W)} (he₁ : IsClosedEmbedding e₁) (he₂ : IsClosedEmbedding e₂)
    (hecov : range e₁ ∪ range e₂ = univ)
    (hemeet : ∀ x y, e₁ x = e₂ y ↔
      ∃ u : Circle × ℂ, ‖u.2‖ ≤ 1 ∧ i₁ (z₁ u) = x ∧ i₂ (z₂ u) = y)
    {i : C(M, W)} (hia₁ : ∀ x, i (a₁ x) = e₁ (i₁ x.1)) :
    ConnectedSpace W ∧ Bijective ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom i))) ∧
      Surjective ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom e₁))) ∧
      (∀ v, (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom e₂)).hom v = 0) ∧
      Bijective fun p : _ × _ => ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of
          ℤ (ULift.{0} ℤ))).map
          (TopCat.ofHom e₁))).hom p.1 + ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom e₂))).hom p.2 := by
  set M₀ := ModuleCat.of ℤ (ULift.{0} ℤ) with hM₀
  have hball : Convex ℝ (closedBall (0 : ℂ) 1) := convex_closedBall 0 1
  have : PathConnectedSpace ↥(closedBall (0 : ℂ) 1) := isPathConnected_iff_pathConnectedSpace.1
    (hball.isPathConnected ⟨0, by simp⟩)
  let κ : C(Circle × ↥(closedBall (0 : ℂ) 1), Circle × ℂ) := ⟨fun p => (p.1, p.2.1), by fun_prop⟩
  have hκ : IsEmbedding κ := IsEmbedding.id.prodMap IsEmbedding.subtypeVal
  have hκr : range κ = {u | ‖u.2‖ ≤ 1} := by
    ext u
    exact ⟨fun ⟨p, hp⟩ => hp ▸ mem_closedBall_zero_iff.1 p.2.2,
      fun hu => ⟨(u.1, ⟨u.2, mem_closedBall_zero_iff.2 hu⟩), rfl⟩⟩
  let one : ↥(closedBall (0 : ℂ) 1) := ⟨1, by simp⟩
  let o' : C(Circle, Circle × ℂ) := ⟨fun u => (u, 1), by fun_prop⟩
  let o : C(Circle, Circle × ↥(closedBall (0 : ℂ) 1)) := ⟨fun u => (u, one), by fun_prop⟩
  -- the gluing
  let s₁ := i₁.comp (z₁.comp κ)
  let s₂ := i₂.comp (z₂.comp κ)
  have hr₁ : range s₁ = i₁ '' (z₁ '' {u | ‖u.2‖ ≤ 1}) := by
    rw [← hκr, ← range_comp, ← range_comp]
    rfl
  have hr₂ : range s₂ = i₂ '' (z₂ '' {u | ‖u.2‖ ≤ 1}) := by
    rw [← hκr, ← range_comp, ← range_comp]
    rfl
  obtain ⟨Q₁, hQ₁, hsQ₁, hd₁⟩ := exists_seamNhd hW₁ hi₁ hb₁ hz₁
  obtain ⟨Q₂, hQ₂, hsQ₂, hd₂⟩ := exists_seamNhd hW₂ hi₂ hb₂ hz₂
  have hseam : ∀ p, e₁ (s₁ p) = e₂ (s₂ p) := fun p =>
    (hemeet _ _).2 ⟨κ p, hκr.subset (mem_range_self p), rfl, rfl⟩
  have hseamMeet : ∀ x y, e₁ x = e₂ y → ∃ p, s₁ p = x ∧ s₂ p = y := fun x y h => by
    obtain ⟨u, hu, rfl, rfl⟩ := (hemeet x y).1 h
    obtain ⟨p, rfl⟩ := hκr.symm.subset hu
    exact ⟨p, rfl, rfl⟩
  obtain ⟨-, hWone, -⟩ := homology_of_pieces M₀ he₁ he₂ hecov (s₁ := s₁) (s₂ := s₂)
    (hi₁.comp (hz₁.isEmbedding.comp hκ)) hseam hseamMeet
    hQ₁ hQ₂ (hr₁ ▸ hsQ₁) (hr₂ ▸ hsQ₂) (hr₁ ▸ hd₁) (hr₂ ▸ hd₂)
  obtain ⟨hgenW, -, hWtwo⟩ := homology_of_pieces M₀ he₂ he₁ ((union_comm _ _).trans hecov)
    (s₁ := s₂) (s₂ := s₁) (hi₂.comp (hz₂.isEmbedding.comp hκ)) (fun p => (hseam p).symm)
    (fun y x h => (hseamMeet x y h.symm).imp fun p hp => hp.symm)
    hQ₂ hQ₁ (hr₂ ▸ hsQ₂) (hr₁ ▸ hsQ₁) (hr₂ ▸ hd₂) (hr₁ ▸ hd₁)
  have hs₂H : Bijective ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj M₀).map
      (TopCat.ofHom s₂))) := by
    have h : Bijective ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj M₀).map
        (TopCat.ofHom (i₂.comp (z₂.comp o'))))) := by
      rw [show TopCat.ofHom (i₂.comp (z₂.comp o')) =
        TopCat.ofHom o' ≫ TopCat.ofHom z₂ ≫ TopCat.ofHom i₂ from rfl, Functor.map_comp,
        Functor.map_comp, ConcreteCategory.coe_comp, ConcreteCategory.coe_comp]
      exact (hiH₂.comp hH₂).comp (bijective_homology_circle_prod_one 1)
    rw [show TopCat.ofHom (i₂.comp (z₂.comp o')) = TopCat.ofHom o ≫ TopCat.ofHom s₂ from rfl,
      Functor.map_comp, ConcreteCategory.coe_comp, Bijective.of_comp_iff _
        (bijective_homology_circle_prod hball one 1)] at h
    exact h
  have hP₂ : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj M₀).obj
      (TopCat.of (Circle × ↥(closedBall (0 : ℂ) 1)))) := by
    have := subsingleton_singularHomology_circle (n := 2) le_rfl
    exact (bijective_homology_circle_prod hball one 2).2.subsingleton
  have hz₁zero : ∀ {P : Type} [TopologicalSpace P] (g : C(P, Circle × ℂ)) p,
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj M₀).map
        (TopCat.ofHom (z₁.comp g))).hom p = 0 := fun g p => by
    rw [homology_map_comp_apply, hH₁]
  have he₂zero : ∀ v, (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj M₀).map
      (TopCat.ofHom e₂)).hom v = 0 := fun v => by
    obtain ⟨p, rfl⟩ := hs₂H.2 v
    rw [← homology_map_comp_apply,
      show e₂.comp s₂ = (e₁.comp i₁).comp (z₁.comp κ) from
        ContinuousMap.ext fun p => (hseam p).symm,
      homology_map_comp_apply, hz₁zero, map_zero]
  have hE₁ := hWone hs₂H
  have hE₂ : Bijective fun p : _ × _ =>
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj M₀).map
        (TopCat.ofHom e₁))).hom p.1 + ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
          M₀).map (TopCat.ofHom e₂))).hom p.2 := by
    have h := (hWtwo hs₂H.1 hP₂).comp (Equiv.prodComm _ _).bijective
    convert h using 1
    exact funext fun p => add_comm _ _
  have hconn : ConnectedSpace W := by
    rw [connectedSpace_iff_univ, ← hecov]
    exact (isConnected_range e₁.continuous).union
      ⟨e₁ (i₁ (z₁ (1, 0))), mem_range_self _, _, ((hemeet _ _).2 ⟨(1, 0), by simp, rfl, rfl⟩).symm⟩
      (isConnected_range e₂.continuous)
  -- the boundary of the first piece cut along the torus, and the boundary of the gluing
  let τ : C(Circle × Circle, Circle × ℂ) := ⟨fun p => (p.1, p.2), by fun_prop⟩
  have hτ : IsEmbedding τ := IsEmbedding.id.prodMap IsEmbedding.subtypeVal
  have hτr : range τ = {u | ‖u.2‖ = 1} := by
    ext u
    exact ⟨fun ⟨p, hp⟩ => hp ▸ Circle.norm_coe p.2,
      fun hu => ⟨(u.1, ⟨u.2, mem_sphere_zero_iff_norm.2 hu⟩), rfl⟩⟩
  have hout : ∀ {N : Type} [TopologicalSpace N] {z : C(Circle × ℂ, N)} (_ : IsOpenEmbedding z)
      {u : Circle × ℂ} (_ : ‖u.2‖ = 1), z u ∈ (z '' {u | ‖u.2‖ < 1})ᶜ := by
    intro N _ z hz u hu1 ⟨u', hu', e⟩
    obtain rfl := hz.injective e
    exact ne_of_lt (show ‖u'.2‖ < 1 from hu') hu1
  let t₁ : C(Circle × Circle, ↥(z₁ '' {u | ‖u.2‖ < 1})ᶜ) :=
    ⟨fun p => ⟨z₁ (τ p), hout hz₁ (Circle.norm_coe p.2)⟩, (z₁.comp τ).continuous.subtype_mk _⟩
  let t₂ : C(Circle × Circle, ↥(z₂ '' {u | ‖u.2‖ < 1})ᶜ) :=
    ⟨fun p => ⟨z₂ (τ p), hout hz₂ (Circle.norm_coe p.2)⟩, (z₂.comp τ).continuous.subtype_mk _⟩
  let t₀ : C(Circle × Circle, Circle × ↥(closedBall (0 : ℂ) 1)) :=
    ⟨fun p => (p.1, ⟨p.2, mem_closedBall_zero_iff.2 (Circle.norm_coe p.2).le⟩), by fun_prop⟩
  have hq₁ : range t₁ = Subtype.val ⁻¹' (z₁ '' {u | ‖u.2‖ = 1}) := by
    ext x
    rw [mem_preimage, ← hτr, ← range_comp]
    exact exists_congr fun p => Subtype.ext_iff
  have hq₂ : range t₂ = Subtype.val ⁻¹' (z₂ '' {u | ‖u.2‖ = 1}) := by
    ext x
    rw [mem_preimage, ← hτr, ← range_comp]
    exact exists_congr fun p => Subtype.ext_iff
  have hq₀ : range t₀ = {p | ‖(p.2 : ℂ)‖ = 1} := by
    ext u
    exact ⟨fun ⟨p, hp⟩ => hp ▸ Circle.norm_coe p.2,
      fun hu => ⟨(u.1, ⟨u.2, mem_sphere_zero_iff_norm.2 hu⟩), rfl⟩⟩
  obtain ⟨R₁, hR₁, htR₁, hf₁⟩ := exists_annulusNhd hz₁
  obtain ⟨R₂, hR₂, htR₂, hf₂⟩ := exists_annulusNhd hz₂
  have ht₁ : IsEmbedding t₁ :=
    (hz₁.isEmbedding.comp hτ).codRestrict _ fun p => hout hz₁ (Circle.norm_coe p.2)
  have hmeetM : ∀ x y, a₁ x = a₂ y → ∃ p, t₁ p = x ∧ t₂ p = y := fun x y h => by
    obtain ⟨u, hu, hx, hy⟩ := (hmeet x y).1 h
    obtain ⟨p, rfl⟩ := hτr.symm.subset hu
    exact ⟨p, Subtype.ext hx, Subtype.ext hy⟩
  obtain ⟨hgen, -, -⟩ := homology_of_pieces M₀ ha₁ ha₂ hcov (s₁ := t₁) (s₂ := t₂) ht₁
    (fun p => (hmeet _ _).2 ⟨τ p, Circle.norm_coe p.2, rfl, rfl⟩) hmeetM
    hR₁ hR₂ (hq₁ ▸ htR₁) (hq₂ ▸ htR₂) (hq₁ ▸ hf₁) (hq₂ ▸ hf₂)
  let ι₁ : C(↥(z₁ '' {u | ‖u.2‖ < 1})ᶜ, M₁) := ⟨Subtype.val, continuous_subtype_val⟩
  let ι₂ : C(↥(z₂ '' {u | ‖u.2‖ < 1})ᶜ, M₂) := ⟨Subtype.val, continuous_subtype_val⟩
  have : T2Space M₁ := by
    have := hW₁.2.1
    exact hi₁.t2Space
  have hι₁ : IsClosedEmbedding ι₁ :=
    (hz₁.isOpenMap _ (isOpen_lt continuous_snd.norm continuous_const)).isClosed_compl
      |>.isClosedEmbedding_subtypeVal
  have hzκ : IsClosedEmbedding (z₁.comp κ) :=
    (z₁.comp κ).continuous.isClosedEmbedding (hz₁.injective.comp hκ.injective)
  have hcov₁ : range ι₁ ∪ range (z₁.comp κ) = univ := eq_univ_of_forall fun x => by
    by_cases hx : x ∈ z₁ '' {u | ‖u.2‖ < 1}
    · obtain ⟨u, hu, rfl⟩ := hx
      replace hu : ‖u.2‖ < 1 := hu
      obtain ⟨p, rfl⟩ := hκr.symm.subset (show u ∈ {u | ‖u.2‖ ≤ 1} from hu.le)
      exact Or.inr ⟨p, rfl⟩
    · exact Or.inl ⟨⟨x, hx⟩, rfl⟩
  have hmeet₁ : ∀ x y, ι₁ x = (z₁.comp κ) y → ∃ p, t₁ p = x ∧ t₀ p = y := fun x y h => by
    have h' : (x : M₁) = z₁ (κ y) := h
    have hy : ‖(y.2 : ℂ)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 y.2.2)
      (not_lt.1 fun hlt => x.2 ⟨κ y, hlt, h'.symm⟩)
    obtain ⟨p, rfl⟩ := hq₀.symm.subset hy
    exact ⟨p, Subtype.ext h'.symm, rfl⟩
  have hR₀ : IsOpen {p : Circle × closedBall (0 : ℂ) 1 | 1 / 2 < ‖(p.2 : ℂ)‖} :=
    isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd).norm
  have htR₀ : range t₀ ⊆ {p : Circle × closedBall (0 : ℂ) 1 | 1 / 2 < ‖(p.2 : ℂ)‖} :=
    fun p hp => show 1 / 2 < ‖(p.2 : ℂ)‖ by rw [hq₀.subset hp]; norm_num
  obtain ⟨hgen₁, -, -⟩ := homology_of_pieces M₀ hι₁ hzκ hcov₁ (s₁ := t₁) (s₂ := t₀) ht₁
    (fun p => rfl) hmeet₁ hR₁ hR₀ (hq₁ ▸ htR₁) htR₀ (hq₁ ▸ hf₁) (hq₀ ▸ deformsInto_rim)
  obtain ⟨hagree, -⟩ := mayerVietoris_of_pieces M₀ hι₁ hzκ hcov₁ (s₁ := t₁) (s₂ := t₀) ht₁
    (fun p => rfl) hmeet₁ hR₁ hR₀ (hq₁ ▸ htR₁) htR₀ (hq₁ ▸ hf₁) (hq₀ ▸ deformsInto_rim)
  -- the first piece of the boundary carries the first homology
  let c₁ : C(Circle, ↥(z₁ '' {u | ‖u.2‖ < 1})ᶜ) :=
    ⟨fun u => ⟨z₁ (u, 1), hout hz₁ (u := (u, 1)) norm_one⟩, by fun_prop⟩
  have hcc : a₂.comp c₂ = a₁.comp c₁ := ContinuousMap.ext fun u =>
    ((hmeet _ _).2 ⟨(u, 1), norm_one, rfl, (hc₂ u).symm⟩).symm
  have hsurj : Surjective ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj M₀).map
      (TopCat.ofHom a₁))) := fun y => by
    obtain ⟨u, v, rfl⟩ := hgen y
    obtain ⟨q, rfl⟩ := hC₂.2 v
    refine ⟨u + ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj M₀).map
      (TopCat.ofHom c₁))).hom q, ?_⟩
    rw [map_add, ← homology_map_comp_apply, ← homology_map_comp_apply, hcc]
  have hι₂c : Bijective ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj M₀).map
      (TopCat.ofHom ι₂))) := by
    have e : TopCat.ofHom c₂ ≫ TopCat.ofHom ι₂ = TopCat.ofHom o' ≫ TopCat.ofHom z₂ := by
      ext u
      exact hc₂ u
    have h := hH₂.comp (bijective_homology_circle_prod_one 1)
    rw [← ConcreteCategory.coe_comp, ← Functor.map_comp, ← e, Functor.map_comp,
      ConcreteCategory.coe_comp, Bijective.of_comp_iff _ hC₂] at h
    exact h
  have hval : i.comp a₁ = (e₁.comp i₁).comp ι₁ := ContinuousMap.ext hia₁
  refine ⟨hconn, ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩, hE₁.2, he₂zero,
    hE₂⟩
  · obtain ⟨p, rfl⟩ := hsurj x
    rw [← homology_map_comp_apply, hval, homology_map_comp_apply, homology_map_comp_apply,
      map_eq_zero_iff _ hE₁.1, map_eq_zero_iff _ hiH₁.1] at hx
    obtain ⟨t, rfl, ht⟩ := (hagree 1 p 0).1 (by rw [hx, map_zero])
    have h2 : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj M₀).map
        (TopCat.ofHom t₂)).hom t = 0 := by
      refine hι₂c.1 ?_
      rw [map_zero, ← homology_map_comp_apply,
        show ι₂.comp t₂ = (z₂.comp κ).comp t₀ from rfl, homology_map_comp_apply, ht, map_zero]
    rw [← homology_map_comp_apply,
      show a₁.comp t₁ = a₂.comp t₂ from ContinuousMap.ext fun p =>
        (hmeet _ _).2 ⟨τ p, Circle.norm_coe p.2, rfl, rfl⟩,
      homology_map_comp_apply, h2, map_zero]
  · obtain ⟨w, rfl⟩ := hE₁.2 y
    obtain ⟨m, rfl⟩ := hiH₁.2 w
    obtain ⟨u, v, rfl⟩ := hgen₁ m
    refine ⟨((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj M₀).map
      (TopCat.ofHom a₁))).hom u, ?_⟩
    rw [← homology_map_comp_apply, hval, homology_map_comp_apply, homology_map_comp_apply,
      hz₁zero κ v, add_zero]

end FarTopology.Rank

end
