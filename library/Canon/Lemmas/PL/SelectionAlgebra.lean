/-
Operations with maps that are piecewise affine near a point.
-/
import Canon.PL.Groupoid

/-!
# Operations with affine selections

Maps that are, near a point, selections among finitely many affine maps can be cut and pasted along
any sets, combined by affine maps, and compared.

## Main results

* `PL.IsAffineSelectionAt.ite`: cutting and pasting along any set.
* `PL.IsAffineSelectionAt.prodMk`, `PL.IsAffineSelectionAt.pi`: maps into products.
* `PL.IsAffineSelectionAt.max`, `PL.IsAffineSelectionAt.min`, `PL.IsAffineSelectionAt.abs`.
-/

open Filter Set Topology

namespace PL

variable {X V W U : Type*} [TopologicalSpace X] [AddCommGroup V] [Module ℝ V] [AddCommGroup W]
  [Module ℝ W] [AddCommGroup U] [Module ℝ U] {ι : X → V} {f g : X → W} {x : X}

theorem isAffineSelectionAt_affine (a : V →ᵃ[ℝ] W) : IsAffineSelectionAt ι (fun y => a (ι y)) x :=
  isAffineSelectionAt_of_eventually_eq_affine a (.of_forall fun _ => rfl)

theorem isAffineSelectionAt_const (c : W) : IsAffineSelectionAt ι (fun _ => c) x :=
  isAffineSelectionAt_affine (ι := ι) (AffineMap.const ℝ V c)

/-- A map that is at each point near `x` equal to one of two affine selections is one. -/
theorem IsAffineSelectionAt.of_eventually_or {h : X → W} (hf : IsAffineSelectionAt ι f x)
    (hg : IsAffineSelectionAt ι g x) (h' : ∀ᶠ y in 𝓝 x, h y = f y ∨ h y = g y) :
    IsAffineSelectionAt ι h x := by
  classical
  obtain ⟨u, hu, A, hA⟩ := hf
  obtain ⟨v, hv, B, hB⟩ := hg
  refine ⟨_, inter_mem (inter_mem hu hv) h', A ∪ B, fun y ⟨⟨hyu, hyv⟩, hy⟩ => ?_⟩
  rcases hy with hy | hy
  · obtain ⟨a, ha, h⟩ := hA y hyu
    exact ⟨a, Finset.mem_union_left _ ha, hy.trans h⟩
  · obtain ⟨b, hb, h⟩ := hB y hyv
    exact ⟨b, Finset.mem_union_right _ hb, hy.trans h⟩

/-- **Cutting and pasting** along any set. -/
theorem IsAffineSelectionAt.ite (hf : IsAffineSelectionAt ι f x) (hg : IsAffineSelectionAt ι g x)
    (p : X → Prop) [DecidablePred p] :
    IsAffineSelectionAt ι (fun y => if p y then f y else g y) x :=
  hf.of_eventually_or hg (.of_forall fun y => by by_cases h : p y <;> simp [h])

theorem IsAffineSelectionAt.prodMk {g : X → U} (hf : IsAffineSelectionAt ι f x)
    (hg : IsAffineSelectionAt ι g x) : IsAffineSelectionAt ι (fun y => (f y, g y)) x := by
  classical
  obtain ⟨u, hu, A, hA⟩ := hf
  obtain ⟨v, hv, B, hB⟩ := hg
  refine ⟨u ∩ v, inter_mem hu hv, Finset.image₂ AffineMap.prod A B, fun y hy => ?_⟩
  obtain ⟨a, ha, h⟩ := hA y hy.1
  obtain ⟨b, hb, h'⟩ := hB y hy.2
  exact ⟨_, Finset.mem_image₂_of_mem ha hb, Prod.ext h h'⟩

theorem IsAffineSelectionAt.pi {κ : Type*} [Finite κ] {f : X → κ → ℝ}
    (h : ∀ i, IsAffineSelectionAt ι (fun y => f y i) x) : IsAffineSelectionAt ι f x := by
  classical
  have := Fintype.ofFinite κ
  choose u hu A hA using h
  refine ⟨⋂ i, u i, iInter_mem.2 hu, (Fintype.piFinset A).image AffineMap.pi,
    fun y hy => ?_⟩
  choose a ha h using fun i => hA i y (mem_iInter.1 hy i)
  exact ⟨_, Finset.mem_image_of_mem _ (Fintype.mem_piFinset.2 ha), funext h⟩

/-- An affine map after an affine selection. -/
theorem IsAffineSelectionAt.affine (hf : IsAffineSelectionAt ι f x) (a : W →ᵃ[ℝ] U) :
    IsAffineSelectionAt ι (fun y => a (f y)) x := by
  classical
  obtain ⟨u, hu, A, hA⟩ := hf
  refine ⟨u, hu, A.image a.comp, fun y hy => ?_⟩
  obtain ⟨b, hb, h⟩ := hA y hy
  exact ⟨_, Finset.mem_image_of_mem _ hb, congrArg a h⟩

/-- A linear map after an affine selection. -/
theorem IsAffineSelectionAt.linear (hf : IsAffineSelectionAt ι f x) (a : W →ₗ[ℝ] U) :
    IsAffineSelectionAt ι (fun y => a (f y)) x :=
  hf.affine a.toAffineMap

theorem IsAffineSelectionAt.apply {κ : Type*} {f : X → κ → ℝ} (hf : IsAffineSelectionAt ι f x)
    (i : κ) : IsAffineSelectionAt ι (fun y => f y i) x :=
  hf.linear (LinearMap.proj i)

theorem IsAffineSelectionAt.add (hf : IsAffineSelectionAt ι f x) (hg : IsAffineSelectionAt ι g x) :
    IsAffineSelectionAt ι (fun y => f y + g y) x :=
  (hf.prodMk hg).linear (LinearMap.fst ℝ W W + LinearMap.snd ℝ W W)

theorem IsAffineSelectionAt.sub (hf : IsAffineSelectionAt ι f x) (hg : IsAffineSelectionAt ι g x) :
    IsAffineSelectionAt ι (fun y => f y - g y) x :=
  (hf.prodMk hg).linear (LinearMap.fst ℝ W W - LinearMap.snd ℝ W W)

theorem IsAffineSelectionAt.neg (hf : IsAffineSelectionAt ι f x) :
    IsAffineSelectionAt ι (fun y => -f y) x :=
  hf.linear (-LinearMap.id)

theorem IsAffineSelectionAt.const_smul (hf : IsAffineSelectionAt ι f x) (c : ℝ) :
    IsAffineSelectionAt ι (fun y => c • f y) x :=
  hf.linear (c • LinearMap.id)

theorem IsAffineSelectionAt.smul_const {f : X → ℝ} (hf : IsAffineSelectionAt ι f x) (c : W) :
    IsAffineSelectionAt ι (fun y => f y • c) x :=
  hf.linear (LinearMap.toSpanSingleton ℝ W c)

section Real

variable {f g : X → ℝ}

theorem IsAffineSelectionAt.const_mul (hf : IsAffineSelectionAt ι f x) (c : ℝ) :
    IsAffineSelectionAt ι (fun y => c * f y) x :=
  hf.const_smul c

theorem IsAffineSelectionAt.mul_const (hf : IsAffineSelectionAt ι f x) (c : ℝ) :
    IsAffineSelectionAt ι (fun y => f y * c) x :=
  hf.smul_const c

theorem IsAffineSelectionAt.max (hf : IsAffineSelectionAt ι f x) (hg : IsAffineSelectionAt ι g x) :
    IsAffineSelectionAt ι (fun y => max (f y) (g y)) x :=
  hf.of_eventually_or hg (.of_forall fun y => max_choice (f y) (g y))

theorem IsAffineSelectionAt.min (hf : IsAffineSelectionAt ι f x) (hg : IsAffineSelectionAt ι g x) :
    IsAffineSelectionAt ι (fun y => min (f y) (g y)) x :=
  hf.of_eventually_or hg (.of_forall fun y => min_choice (f y) (g y))

theorem IsAffineSelectionAt.abs (hf : IsAffineSelectionAt ι f x) :
    IsAffineSelectionAt ι (fun y => |f y|) x :=
  hf.of_eventually_or hf.neg (.of_forall fun y => abs_choice (f y))

end Real

end PL
