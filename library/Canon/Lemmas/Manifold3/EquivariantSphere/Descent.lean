/-
Irreducibility descends along regular coverings.
-/
import Canon.Lemmas.Manifold3.FreeBallMap
import Canon.Lemmas.Manifold3.IrreducibleEuclidean
import Canon.Lemmas.Manifold3.MappingTorusFibre
import Canon.Manifold3.Irreducible

/-!
# Irreducibility descends along regular coverings

Let `p : Y → N` be a covering whose deck transformations are transitive on the fibres, with `Y`
connected and irreducible.  A bicollared sphere of `N` lifts to `Y` and bounds a ball there.
The translates of the lifted sphere are disjoint from it, so two translates of the ball are
disjoint, nested or cover `Y`.  They are not nested by Brouwer's theorem.  If they cover `Y`, the
sphere lies in the open translate, a copy of three-space, and by Alexander's theorem it bounds a
second ball there, whose translates are disjoint from it.  Hence `N` is irreducible.

## Main results

* `Manifold3.exists_ball_in_open_ball`: Alexander's theorem inside an embedded ball.
* `Manifold3.exists_opposite_ball`: the ball on the other side of a sphere.
* `Manifold3.isIrreducible_of_regular_covering`
-/

open Set Metric Topology

noncomputable section

namespace Manifold3

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]

omit [T2Space Y] in
/-- In the interior of an embedded ball a sphere with a bicollar bounds a ball. -/
theorem exists_ball_in_open_ball {h : closedBall (0 : E3) 1 → Y} (hh : IsEmbedding h)
    (hho : IsOpen (h '' {x | ‖(x : E3)‖ < 1}))
    {c : sphere (0 : E3) 1 × ℝ → Y} (hc : IsOpenEmbedding c)
    (hS : (range fun s => c (s, 0)) ⊆ h '' {x | ‖(x : E3)‖ < 1}) :
    ∃ g : closedBall (0 : E3) 1 → Y, IsEmbedding g ∧ IsOpen (g '' {x | ‖(x : E3)‖ < 1}) ∧
      (g '' {x | ‖(x : E3)‖ = 1}) = (range fun s => c (s, 0)) ∧
      range g ⊆ h '' {x | ‖(x : E3)‖ < 1} := by
  have : CompactSpace (sphere (0 : E3) 1) := isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  obtain ⟨φ⟩ : Nonempty (E3 ≃ₜ ball (0 : E3) 1) := ⟨Homeomorph.unitBall⟩
  let i : ball (0 : E3) 1 → closedBall (0 : E3) 1 := Set.inclusion ball_subset_closedBall
  let j : E3 → Y := h ∘ (i ∘ φ)
  have hjr : range j = h '' {x | ‖(x : E3)‖ < 1} := by
    rw [range_comp h, φ.surjective.range_comp, range_inclusion]
    simp only [mem_ball_zero_iff]
  have hi : IsEmbedding i := IsEmbedding.inclusion _
  have hj : IsOpenEmbedding j := ⟨hh.comp (hi.comp φ.isEmbedding), hjr ▸ hho⟩
  -- a thinner bicollar inside the open ball
  obtain ⟨U, V, hU, hV, hSU, h0V, hUV⟩ := generalized_tube_lemma
    (isCompact_univ (X := sphere (0 : E3) 1)) (isCompact_singleton (x := (0 : ℝ)))
    (hho.preimage hc.continuous) (by
      rintro ⟨s, t⟩ ⟨-, rfl : t = 0⟩
      exact hS ⟨s, rfl⟩)
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.1 hV 0 (h0V rfl)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ ≃ₜ ball (0 : ℝ) 1, (ψ 0 : ℝ) = 0 :=
    ⟨Homeomorph.unitBall, by simp⟩
  let r : ℝ → ℝ := fun t => ε * (ψ t : ℝ)
  have hv : IsOpenEmbedding (fun t => (ψ t : ℝ)) :=
    isOpen_ball.isOpenEmbedding_subtypeVal.comp ψ.isOpenEmbedding
  have hr : IsOpenEmbedding r := (Homeomorph.mulLeft₀ ε hε.ne').isOpenEmbedding.comp hv
  let c' : sphere (0 : E3) 1 × ℝ → Y := fun a => c (a.1, r a.2)
  have hc' : IsOpenEmbedding c' := hc.comp (IsOpenEmbedding.id.prodMap hr)
  have hmem : ∀ a, c' a ∈ range j := fun a => by
    rw [hjr]
    refine hUV (mk_mem_prod (hSU (mem_univ a.1)) (hεV (mem_ball_zero_iff.2 ?_)))
    rw [norm_mul, Real.norm_of_nonneg hε.le]
    exact mul_lt_of_lt_one_right hε (mem_ball_zero_iff.1 (ψ a.2).2)
  choose c'' hc'' using hmem
  have hc''e : IsOpenEmbedding c'' :=
    IsOpenEmbedding.of_comp c'' hj (by rw [show j ∘ c'' = c' from funext hc'']; exact hc')
  obtain ⟨f, hf, hfo, hfS⟩ := exists_ball_of_bicollar_euclidean hc''e
  refine ⟨j ∘ f, hj.isEmbedding.comp hf, ?_, ?_, (range_comp_subset_range f j).trans hjr.le⟩
  · rw [image_comp]
    exact hj.isOpenMap _ hfo
  · have h0 : r 0 = 0 := by simp [r, hψ]
    rw [image_comp, hfS, ← range_comp]
    exact congrArg range (funext fun s => (hc'' (s, 0)).trans (by simp [c', h0]))

/-- The open ball of an embedded closed ball misses its boundary sphere. -/
theorem disjoint_image_sphere {X : Type*} [TopologicalSpace X] {f : closedBall (0 : E3) 1 → X}
    (hf : IsEmbedding f) :
    Disjoint (f '' {x | ‖(x : E3)‖ < 1}) (f '' {x | ‖(x : E3)‖ = 1}) :=
  (disjoint_image_iff hf.injective).2 (disjoint_left.2 fun _ h h' => h.ne h')

/-- Of two balls with the same boundary the open part of one lies in or misses the other. -/
theorem subset_or_disjoint_of_isEmbedding {f g : closedBall (0 : E3) 1 → Y} (hf : IsEmbedding f)
    (hfo : IsOpen (f '' {x | ‖(x : E3)‖ < 1})) (hg : IsEmbedding g)
    (hS : g '' {x | ‖(x : E3)‖ = 1} = f '' {x | ‖(x : E3)‖ = 1}) :
    g '' {x | ‖(x : E3)‖ < 1} ⊆ f '' {x | ‖(x : E3)‖ < 1} ∨
      Disjoint (g '' {x | ‖(x : E3)‖ < 1}) (range f) := by
  have : CompactSpace (closedBall (0 : E3) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  rcases (isPreconnected_image_lt hg.continuous).subset_or_subset hfo
    (isCompact_range hf.continuous).isClosed.isOpen_compl
    (disjoint_compl_right_iff_subset.2 (image_subset_range _ _))
    (fun y hy => by
      by_cases h : y ∈ range f
      · rw [range_eq_image_union_image f, ← hS] at h
        exact Or.inl (h.resolve_right (disjoint_left.1 (disjoint_image_sphere hg) hy))
      · exact Or.inr h) with h | h
  exacts [Or.inl h, Or.inr (disjoint_compl_left.mono_left h)]

/-- If an open ball and its translate cover the space, while the translate of the boundary
sphere misses the sphere, the sphere also bounds a ball outside the first one. -/
theorem exists_opposite_ball [PreconnectedSpace Y] {f : closedBall (0 : E3) 1 → Y}
    (hf : IsEmbedding f) (hfo : IsOpen (f '' {x | ‖(x : E3)‖ < 1}))
    {c : sphere (0 : E3) 1 × ℝ → Y} (hc : IsOpenEmbedding c)
    (hfS : f '' {x | ‖(x : E3)‖ = 1} = range fun s => c (s, 0)) (d : Y ≃ₜ Y)
    (hfree : ∀ y, d y ≠ y)
    (huniv : f '' {x | ‖(x : E3)‖ < 1} ∪ d '' (f '' {x | ‖(x : E3)‖ < 1}) = univ) :
    ∃ g : closedBall (0 : E3) 1 → Y, IsEmbedding g ∧ IsOpen (g '' {x | ‖(x : E3)‖ < 1}) ∧
      (g '' {x | ‖(x : E3)‖ = 1}) = (range fun s => c (s, 0)) ∧
      Disjoint (g '' {x | ‖(x : E3)‖ < 1}) (range f) := by
  have : CompactSpace (closedBall (0 : E3) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have h2 : ¬ f '' {x | ‖(x : E3)‖ < 1} ⊆ d '' (f '' {x | ‖(x : E3)‖ < 1}) := fun hsub =>
    not_image_subset_of_forall_ne hf d.symm.continuous
      (fun y hy => hfree y ((congrArg d hy).symm.trans (d.apply_symm_apply y)))
      ((image_mono hsub).trans_eq (d.symm_image_image _))
  have hDS := disjoint_image_sphere hf
  rw [hfS] at hDS
  have hSd : (range fun s => c (s, 0)) ⊆ (d ∘ f) '' {x | ‖(x : E3)‖ < 1} := fun y hy => by
    rw [image_comp]
    exact (huniv.ge (mem_univ y)).resolve_left fun h => disjoint_left.1 hDS h hy
  obtain ⟨g, hg, hgo, hgS, hgd⟩ := exists_ball_in_open_ball (d.isEmbedding.comp hf)
    (by rw [image_comp]; exact d.isOpenMap _ hfo) hc hSd
  refine ⟨g, hg, hgo, hgS, ?_⟩
  rw [image_comp] at hgd
  -- otherwise the two open balls coincide and the first lies in its translate
  rcases subset_or_disjoint_of_isEmbedding hf hfo hg (hgS.trans hfS.symm) with h | h
  · rcases subset_or_disjoint_of_isEmbedding hg hgo hf (hfS.trans hgS.symm) with h' | h'
    · exact absurd (h'.trans ((image_subset_range _ _).trans hgd)) h2
    · exact absurd h (fun hsub => disjoint_left.1 h' (hsub ⟨⟨0, by simp⟩, by simp, rfl⟩)
        (mem_range_self _))
  · exact h

variable {N : Type*} [TopologicalSpace N] [T2Space N] [PreconnectedSpace Y]


/-- A Hausdorff space with a connected irreducible regular covering space is irreducible. -/
theorem isIrreducible_of_regular_covering {p : Y → N} (hp : IsCoveringMap p)
    (hps : Function.Surjective p)
    (hreg : ∀ a b, p a = p b → ∃ d : Y ≃ₜ Y, p ∘ d = p ∧ d a = b) (hY : IsIrreducible Y) :
    IsIrreducible N := by
  intro c hc
  have := simplyConnectedSpace_sphere_prod_real
  have := locallyPathConnectedSpace_sphere_prod_real
  have : CompactSpace (closedBall (0 : E3) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  let a₀ : sphere (0 : E3) 1 × ℝ := (⟨EuclideanSpace.single 0 1, by simp⟩, 0)
  obtain ⟨e₀, he₀⟩ := hps (c a₀)
  obtain ⟨c', ⟨-, hc'⟩, -⟩ :=
    hp.existsUnique_continuousMap_lifts ⟨c, hc.continuous⟩ a₀ e₀ he₀
  have hc'p : ∀ a, p (c' a) = c a := fun a => congrFun hc' a
  have hc'e : IsOpenEmbedding c' :=
    hp.isLocalHomeomorph.isOpenEmbedding_of_comp (by rw [show p ∘ c' = c from hc']; exact hc)
      c'.continuous
  set S := range fun s => c' (s, 0) with hS
  -- deck transformations without fixed point move the sphere off itself
  have hoff : ∀ d : Y ≃ₜ Y, p ∘ d = p → (∀ y, d y ≠ y) → Disjoint S (d '' S) := by
    intro d hd hfix
    rw [disjoint_left]
    rintro _ ⟨b, rfl⟩ ⟨_, ⟨a, rfl⟩, hab⟩
    have h2 : c (b, 0) = c (a, 0) := (hc'p _).symm.trans
      (((congrArg p hab).symm.trans (congrFun hd _)).trans (hc'p _))
    obtain rfl : b = a := (Prod.ext_iff.1 (hc.injective h2)).1
    exact hfix _ hab
  have hfix : ∀ d : Y ≃ₜ Y, p ∘ d = p → (∃ y, d y = y) → ∀ y, d y = y := fun d hd ⟨z, hz⟩ =>
    congrFun (hp.eq_of_comp_eq d.continuous continuous_id hd z hz)
  -- a ball meeting none of its other translates
  have key : ∃ f : closedBall (0 : E3) 1 → Y, IsEmbedding f ∧
      IsOpen (f '' {x | ‖(x : E3)‖ < 1}) ∧ f '' {x | ‖(x : E3)‖ = 1} = S ∧
      ∀ d : Y ≃ₜ Y, p ∘ d = p → (∀ y, d y ≠ y) →
        f '' {x | ‖(x : E3)‖ < 1} ∪ d '' (f '' {x | ‖(x : E3)‖ < 1}) ≠ univ := by
    obtain ⟨f, hf, hfo, hfS⟩ := hY c' hc'e
    by_cases hgood : ∀ d : Y ≃ₜ Y, p ∘ d = p → (∀ y, d y ≠ y) →
        f '' {x | ‖(x : E3)‖ < 1} ∪ d '' (f '' {x | ‖(x : E3)‖ < 1}) ≠ univ
    · exact ⟨f, hf, hfo, hfS, hgood⟩
    push Not at hgood
    obtain ⟨d, hd, hd0, hdf⟩ := hgood
    obtain ⟨g, hg, hgo, hgS, hgf⟩ := exists_opposite_ball hf hfo hc'e hfS d hd0 hdf
    refine ⟨g, hg, hgo, hgS, fun e he he0 heg => ?_⟩
    set D := f '' {x | ‖(x : E3)‖ < 1} with hD
    set D' := g '' {x | ‖(x : E3)‖ < 1} with hD'
    -- the composite of the two maps carries the first ball into itself
    have hdD : d '' D' ⊆ D := fun y hy =>
      (hdf.ge (mem_univ y)).resolve_right fun h => disjoint_left.1
        ((disjoint_image_iff d.injective).2 hgf) hy (image_mono (image_subset_range _ _) h)
    have heD : e '' D ⊆ D' := fun y hy =>
      (heg.ge (mem_univ y)).resolve_right fun h => disjoint_left.1
        ((disjoint_image_iff e.injective).2 hgf) h (image_mono (image_subset_range _ _) hy)
    have hde : ∀ y, d (e y) = y := by
      refine hfix (e.trans d) ?_ ?_
      · exact funext fun y => (congrFun hd (e y)).trans (congrFun he y)
      · by_contra hno
        push Not at hno
        refine not_image_subset_of_forall_ne hf (e.trans d).continuous hno ?_
        rw [show ⇑(e.trans d) = d ∘ e from rfl, image_comp]
        exact (image_mono heD).trans hdD
    have hDD : d '' D' = D := hdD.antisymm fun y hy =>
      ⟨e y, heD (mem_image_of_mem e hy), hde y⟩
    -- so the translate of the sphere is the sphere
    have hcl : ∀ u : closedBall (0 : E3) 1 → Y, IsEmbedding u →
        closure (u '' {x | ‖(x : E3)‖ < 1}) = range u := fun u hu =>
      (closure_minimal (image_subset_range _ _) (isCompact_range hu.continuous).isClosed).antisymm
        (range_subset_closure_image hu.continuous)
    have hr : d '' range g = range f := by
      rw [← hcl g hg, ← hcl f hf, d.image_closure, hDD]
    obtain ⟨y, hy⟩ : S.Nonempty := ⟨_, a₀.1, rfl⟩
    have hy' : d y ∈ range f :=
      hr ▸ mem_image_of_mem d (image_subset_range _ _ (hgS.ge hy))
    rw [range_eq_image_union_image f, hfS, ← hD, ← hDD] at hy'
    rcases hy' with ⟨z, hz, hzy⟩ | hy'
    · obtain rfl := d.injective hzy
      exact disjoint_left.1 (disjoint_image_sphere hg) hz (hgS.ge hy)
    · exact disjoint_left.1 (hoff d hd hd0) hy' (mem_image_of_mem d hy)
  obtain ⟨f, hf, hfo, hfS, hdisj⟩ := key
  have hinj : Function.Injective (p ∘ f) := by
    intro x y hxy
    obtain ⟨d, hd, hdxy⟩ := hreg (f x) (f y) hxy
    by_cases h : ∃ z, d z = z
    · exact hf.injective ((hfix d hd h (f x)).symm.trans hdxy)
    push Not at h
    have hdis := disjoint_range_image_of_homeomorph hf hfo d (by rw [hfS]; exact hoff d hd h)
      (hdisj d hd h) (not_image_subset_of_forall_ne hf d.continuous h) fun hsub =>
      not_image_subset_of_forall_ne hf d.symm.continuous
        (fun z hz => h z ((congrArg d hz).symm.trans (d.apply_symm_apply z)))
        ((image_mono hsub).trans_eq (d.symm_image_image _))
    exact absurd ⟨f x, mem_range_self x, hdxy⟩ (disjoint_left.1 hdis (mem_range_self y))
  refine ⟨p ∘ f, ((hp.continuous.comp hf.continuous).isClosedEmbedding hinj).isEmbedding, ?_, ?_⟩
  · rw [image_comp]
    exact hp.isLocalHomeomorph.isOpenMap _ hfo
  · rw [image_comp, hfS, hS, ← range_comp]
    exact congrArg range (funext fun s => hc'p (s, 0))

end Manifold3

end
