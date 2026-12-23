/-
The spaces of isomorphic framed flow categories.
-/
import Canon.Lemmas.StatementNotions.FlowRealization.Framing

/-!
# The spaces of isomorphic framed flow categories

The space that Cohen, Jones and Segal build from a framed flow category depends on the category only
up to isomorphism.

## Main definitions

* `StatementNotions.FlowFraming.comap`: the framing that an isomorphism of topological categories
  carries over.

## Main results

* `StatementNotions.nonempty_flowRealization_iso`: an isomorphism of framed flow categories gives a
  homeomorphism of their spaces.
* `StatementNotions.FlowFraming.Thickening.nonempty_comap_iso`: the same for a framing that is carried
  over.
-/

universe v v' u

open CategoryTheory Topology

namespace StatementNotions

variable {N : ℕ} {d : Fin N → ℕ} {C C' : Type u} [Category.{v} C] [Category.{v'} C']

/-- The spaces of two framed flow categories are homeomorphic if an isomorphism of the categories
carries the levels, the points and the vectors of one to those of the other. -/
theorem nonempty_flowRealization_iso (G : C ⥤ C') [G.Full] (hG : Function.Bijective G.obj)
    {g : C → ℕ} {ι : ∀ ⦃x y : C⦄, (x ⟶ y) → FlowSpace d}
    {φ : ∀ ⦃x y : C⦄, (x ⟶ y) → (Σ i : Fin N, Fin (d i)) → FlowSpace d}
    {g' : C' → ℕ} {ι' : ∀ ⦃x y : C'⦄, (x ⟶ y) → FlowSpace d}
    {φ' : ∀ ⦃x y : C'⦄, (x ⟶ y) → (Σ i : Fin N, Fin (d i)) → FlowSpace d}
    (hg : ∀ x, g x = g' (G.obj x)) (hι : ∀ ⦃x y : C⦄ (f : x ⟶ y), ι f = ι' (G.map f))
    (hφ : ∀ ⦃x y : C⦄ (f : x ⟶ y), φ f = φ' (G.map f)) (ε R : ℝ) :
    Nonempty (flowRealization g ι φ ε R ≅ flowRealization g' ι' φ' ε R) := by
  obtain rfl : g = fun x => g' (G.obj x) := funext hg
  obtain rfl : ι = fun x y f => ι' (G.map f) := by ext; simp [hι]
  obtain rfl : φ = fun x y f => φ' (G.map f) := by ext; simp [hφ]
  let e : FlowCells (fun x => g' (G.obj x)) ε R d ≃ₜ FlowCells g' ε R d :=
    (Homeomorph.refl _).sumCongr
      ((Equiv.sigmaCongrLeft (β := fun x => FlowSpace.cell d ε R (g' x))
        (Equiv.ofBijective _ hG)).toHomeomorphOfContinuousOpen
      (continuous_sigma fun x => continuous_sigmaMk
        (σ := fun x => FlowSpace.cell d ε R (g' x)) (i := G.obj x))
      (isOpenMap_sigma.2 fun x => isOpenMap_sigmaMk
        (σ := fun x => FlowSpace.cell d ε R (g' x)) (i := G.obj x)))
  have h {x y : C} (a : FlowSpace.cell d ε R (g' (G.obj x)))
      (b : FlowSpace.cell d ε R (g' (G.obj y))) :
      FlowGlues (fun x => g' (G.obj x))
        (flowTube (fun x y f => ι' (G.map f)) fun x y f => φ' (G.map f)) ε R a b ↔
      FlowGlues g' (flowTube ι' φ') ε R a b :=
    and_congr_right fun _ => ⟨fun ⟨f, hf⟩ => ⟨G.map f, hf⟩, by
      rintro ⟨f, hf⟩
      obtain ⟨f, rfl⟩ := G.map_surjective f
      exact ⟨f, hf⟩⟩
  have hr (c c' : FlowCells (fun x => g' (G.obj x)) ε R d) :
      FlowRel (fun x => g' (G.obj x))
        (flowTube (fun x y f => ι' (G.map f)) fun x y f => φ' (G.map f)) ε R c c' ↔
      FlowRel g' (flowTube ι' φ') ε R (e c) (e c') := by
    refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
    · rintro ⟨x, y, a, b, hab, rfl, rfl⟩
      exact ⟨G.obj x, G.obj y, a, b, (h a b).1 hab, rfl, rfl⟩
    · rintro ⟨x, y, a, b, hab, hc, hc'⟩
      obtain ⟨x, rfl⟩ := hG.2 x
      obtain ⟨y, rfl⟩ := hG.2 y
      exact ⟨x, y, a, b, (h a b).2 hab, e.injective hc, e.injective hc'⟩
    · rintro ⟨x, a, ha, hn, rfl, rfl⟩
      refine ⟨G.obj x, a, ha, fun y b hab => ?_, rfl, rfl⟩
      obtain ⟨y, rfl⟩ := hG.2 y
      exact hn y b ((h a b).2 hab)
    · rintro ⟨x, a, ha, hn, hc, hc'⟩
      obtain ⟨x, rfl⟩ := hG.2 x
      exact ⟨x, a, ha, fun y b hab => hn _ b ((h a b).1 hab), e.injective hc, e.injective hc'⟩
  refine ⟨Under.isoMk (TopCat.isoOfHomeo
    { toFun := Quot.map e fun c c' => (hr c c').1
      invFun := Quot.map e.symm fun c c' hc => (hr _ _).2 (by simpa using hc)
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp e.continuous)
      continuous_invFun := continuous_quot_lift _ (continuous_quot_mk.comp e.symm.continuous) })
    (by ext; rfl)⟩
  · rintro ⟨c⟩
    exact congrArg (Quot.mk _) (e.symm_apply_apply c)
  · rintro ⟨c⟩
    exact congrArg (Quot.mk _) (e.apply_symm_apply c)

variable [∀ x y : C, TopologicalSpace (x ⟶ y)] [∀ x y : C', TopologicalSpace (x ⟶ y)] {g : C' → ℕ}

namespace FlowFraming

variable {G : C ⥤ C'}

/-- Two morphisms are equal, with their ends, if their images are. -/
theorem sigma_eq_of_map (hG : Function.Bijective G.obj)
    (hG' : ∀ x y : C, IsHomeomorph fun f : x ⟶ y => G.map f) {x y x' y' : C} {f : x ⟶ y}
    {f' : x' ⟶ y'} (h : (⟨G.obj x, G.obj y, G.map f⟩ : Σ x y : C', x ⟶ y) =
      ⟨G.obj x', G.obj y', G.map f'⟩) : (⟨x, y, f⟩ : Σ x y : C, x ⟶ y) = ⟨x', y', f'⟩ := by
  obtain rfl := hG.1 (congrArg Sigma.fst h)
  have h := eq_of_heq (Sigma.mk.inj h).2
  obtain rfl := hG.1 (congrArg Sigma.fst h)
  rw [(hG' x y).injective (eq_of_heq (Sigma.mk.inj h).2)]

/-- An isomorphism of topological categories carries over framings. -/
def comap (hG : Function.Bijective G.obj) (hG' : ∀ x y : C, IsHomeomorph fun f : x ⟶ y => G.map f)
    (I : FlowFraming C' g d) : FlowFraming C (fun x => g (G.obj x)) d where
  immersion _ _ f := I.immersion (G.map f)
  frame _ _ f := I.frame (G.map f)
  finite := have := I.finite; .of_injective _ hG.1
  compactSpace x y :=
    have := I.compactSpace (G.obj x) (G.obj y)
    (hG' x y).homeomorph.symm.compactSpace
  eq_id_or_lt x y f := (I.eq_id_or_lt (G.map f)).imp_left fun h => by
    obtain rfl : y = x := hG.1 (congrArg Sigma.fst h)
    have h := eq_of_heq (Sigma.mk.inj h).2
    rw [(hG' y y).injective (h.trans (G.map_id y).symm)]
  level_le x := I.level_le (G.obj x)
  continuous_immersion x y := (I.continuous_immersion _ _).comp (hG' x y).continuous
  continuous_frame x y k := (I.continuous_frame _ _ k).comp (hG' x y).continuous
  isBetween_immersion _ _ f := I.isBetween_immersion (G.map f)
  isBetween_frame _ _ f := I.isBetween_frame (G.map f)
  frame_eq_zero _ _ f := I.frame_eq_zero (G.map f)
  immersion_comp _ _ _ f h := by rw [G.map_comp, I.immersion_comp]
  frame_comp _ _ _ f h k := by rw [G.map_comp, I.frame_comp]
  immersion_nonneg _ _ f := I.immersion_nonneg (G.map f)
  immersion_eq_zero_iff x y f i h₁ h₂ := by
    refine (I.immersion_eq_zero_iff (G.map f) i h₁ h₂).trans ⟨?_, ?_⟩
    · rintro ⟨z, h, h', hz, e⟩
      obtain ⟨z, rfl⟩ := hG.2 z
      obtain ⟨h, rfl⟩ := (hG' x z).surjective h
      obtain ⟨h', rfl⟩ := (hG' z y).surjective h'
      exact ⟨z, h, h', hz, (hG' x y).injective ((G.map_comp h h').trans e)⟩
    · rintro ⟨z, h, h', hz, rfl⟩
      exact ⟨G.obj z, G.map h, G.map h', hz, (G.map_comp h h').symm⟩

/-- An isomorphism of topological categories carries over thickenings. -/
def Thickening.comap {I : FlowFraming C' g d} (T : I.Thickening) (hG : Function.Bijective G.obj)
    (hG' : ∀ x y : C, IsHomeomorph fun f : x ⟶ y => G.map f) : (I.comap hG hG').Thickening where
  radius := T.radius
  bound := T.bound
  radius_pos := T.radius_pos
  bound_pos := T.bound_pos
  tube_lt _ _ f := T.tube_lt (G.map f)
  tube_nonneg _ _ f := T.tube_nonneg (G.map f)
  tube_injective _ _ _ _ f f' b b' hx hy hxy hb hb' h :=
    (T.tube_injective (G.map f) (G.map f') b b' hx hy hxy hb hb' h).imp_left
      (sigma_eq_of_map hG hG')
  tube_surjective x y f b hxy hb := (T.tube_surjective (G.map f) b hxy hb).mono fun v hv h h' => by
    obtain ⟨f', b', hb', e⟩ := hv h h'
    obtain ⟨f', rfl⟩ := (hG' x y).surjective f'
    exact ⟨f', b', hb', e⟩

/-- The spaces of isomorphic framed flow categories are homeomorphic. -/
theorem Thickening.nonempty_comap_iso {I : FlowFraming C' g d} (T : I.Thickening)
    (hG : Function.Bijective G.obj) (hG' : ∀ x y : C, IsHomeomorph fun f : x ⟶ y => G.map f) :
    Nonempty ((T.comap hG hG').realization ≅ T.realization) :=
  have : G.Full := ⟨fun {x y} => (hG' x y).surjective⟩
  nonempty_flowRealization_iso G hG (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) _ _

end FlowFraming

end StatementNotions
