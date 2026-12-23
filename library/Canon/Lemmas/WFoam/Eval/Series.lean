import Canon.Lemmas.WFoam.Eval.Frame
import Canon.Lemmas.WFoam.StrandMap.Sign
import Canon.Lemmas.WFoam.GroupLikeOps
import Canon.Lemmas.RingTheory.GradedCompletionLogExp

/-!
# Series of arrow diagrams on strands in frames

The maps between the algebras `𝒜ˢʷ(↑ₙ)` on their completions, and the sequence of classes
given by a series of arrow diagrams on strands inserted in a frame.

## Main definitions

* `WFoamB.ArrowAlgebra.Series`, `rewordSeries`, `placeSeries`, `tailSignSeries`,
  `switchSeries`.
* `WFoamB.ArrowSpace.fillSeries`.
-/

namespace WFoamB

open Diagram

namespace ArrowAlgebra

variable (K : Type*) [Field K] {n m k : ℕ}

/-- The completed algebra of arrow diagrams on `n` strands. -/
abbrev Series (n : ℕ) : Type _ :=
  GradedCompletion (degreePart K n)

variable {K}

/-- A linear map that keeps the number of arrows of every diagram keeps the degree. -/
theorem mem_degreePart_of_forall (f : ArrowAlgebra K n →ₗ[K] ArrowAlgebra K m)
    (h : ∀ D : StrandDiagram n, f (of K D) ∈ degreePart K m D.degree) (d : ℕ)
    (x : ArrowAlgebra K n) (hx : x ∈ degreePart K n d) : f x ∈ degreePart K m d := by
  unfold degreePart at hx
  induction hx using Submodule.span_induction with
  | mem y hy => obtain ⟨D, rfl, rfl⟩ := hy; exact h D
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha

theorem placeHom_mem_degreePart (f : Fin k → Fin n) (hf : Function.Injective f) (d : ℕ)
    (x : ArrowAlgebra K k) (hx : x ∈ degreePart K k d) :
    placeHom K f hf x ∈ degreePart K n d :=
  reword_mem_degreePart (isRewiring_collect f) d hx

theorem tailSign_mem_degreePart (S : Fin n → Bool) (d : ℕ) (x : ArrowAlgebra K n)
    (hx : x ∈ degreePart K n d) : tailSign K S x ∈ degreePart K n d :=
  mem_degreePart_of_forall (tailSign K S).toLinearMap
    (fun D => by
      rw [AlgHom.toLinearMap_apply, tailSign_of]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨D, rfl, rfl⟩)) d x hx

theorem switchStrands_mem_degreePart (S : Fin n → Bool) (d : ℕ) (x : ArrowAlgebra K n)
    (hx : x ∈ degreePart K n d) : switchStrands K S x ∈ degreePart K n d :=
  mem_degreePart_of_forall (switchStrands K S)
    (fun D => by
      rw [switchStrands_of]
      exact Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨_, StrandDiagram.degree_reverseOn S D, rfl⟩)) d x hx

variable (K)

/-- Joining strands, on series. -/
noncomputable def rewordSeries (g : Fin m → List (Fin n)) (hg : IsRewiring g) :
    Series K n →ₗ[K] Series K m :=
  GradedCompletion.mapL (reword K g hg) fun d _ hx => reword_mem_degreePart hg d hx

/-- Drawing strand `j` on strand `f j`, on series. -/
noncomputable def placeSeries (f : Fin k → Fin n) (hf : Function.Injective f) :
    Series K k →ₐ[K] Series K n :=
  GradedCompletion.map (placeHom K f hf) (placeHom_mem_degreePart f hf)

/-- The wen sign of the tails on the strands of `S`, on series. -/
noncomputable def tailSignSeries (S : Fin n → Bool) : Series K n →ₐ[K] Series K n :=
  GradedCompletion.map (tailSign K S) (tailSign_mem_degreePart S)

/-- The orientation switch of the strands of `S`, on series. -/
noncomputable def switchSeries (S : Fin n → Bool) : Series K n →ₗ[K] Series K n :=
  GradedCompletion.mapL (switchStrands K S) (switchStrands_mem_degreePart S)

variable {K}

theorem component_rewordSeries (g : Fin m → List (Fin n)) (hg : IsRewiring g) (d : ℕ)
    (X : Series K n) : GradedCompletion.component (degreePart K m) d (rewordSeries K g hg X) =
      reword K g hg (GradedCompletion.component (degreePart K n) d X) :=
  GradedCompletion.component_mapL _ _ d X

theorem component_placeSeries (f : Fin k → Fin n) (hf : Function.Injective f) (d : ℕ)
    (X : Series K k) : GradedCompletion.component (degreePart K n) d (placeSeries K f hf X) =
      placeHom K f hf (GradedCompletion.component (degreePart K k) d X) :=
  GradedCompletion.component_map _ _ d X

theorem component_tailSignSeries (S : Fin n → Bool) (d : ℕ) (X : Series K n) :
    GradedCompletion.component (degreePart K n) d (tailSignSeries K S X) =
      tailSign K S (GradedCompletion.component (degreePart K n) d X) :=
  GradedCompletion.component_map _ _ d X

theorem component_switchSeries (S : Fin n → Bool) (d : ℕ) (X : Series K n) :
    GradedCompletion.component (degreePart K n) d (switchSeries K S X) =
      switchStrands K S (GradedCompletion.component (degreePart K n) d X) :=
  GradedCompletion.component_mapL _ _ d X

theorem placeSeries_placeSeries {l : ℕ} (f : Fin k → Fin n) (hf : Function.Injective f)
    (f' : Fin n → Fin l) (hf' : Function.Injective f') (X : Series K k) :
    placeSeries K f' hf' (placeSeries K f hf X) = placeSeries K (f' ∘ f) (hf'.comp hf) X := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_placeSeries, component_placeSeries, component_placeSeries, placeHom_placeHom]

theorem placeSeries_congr {f f' : Fin k → Fin n} (hf : Function.Injective f) (h : f = f')
    (X : Series K k) : placeSeries K f hf X = placeSeries K f' (h ▸ hf) X := by
  subst h
  rfl

theorem placeSeries_id (hf : Function.Injective fun i : Fin n => i) (X : Series K n) :
    placeSeries K (fun i => i) hf X = X := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_placeSeries, placeHom_id]

/-- Series drawn on disjoint sets of strands commute. -/
theorem commute_placeSeries {l : ℕ} (f : Fin k → Fin n) (hf : Function.Injective f)
    (f' : Fin l → Fin n) (hf' : Function.Injective f') (hd : ∀ i j, f i ≠ f' j)
    (X : Series K k) (Y : Series K l) :
    Commute (placeSeries K f hf X) (placeSeries K f' hf' Y) := by
  refine GradedCompletion.ext fun d => ?_
  rw [GradedCompletion.component_mul, GradedCompletion.component_mul]
  refine Finset.sum_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_ fun p _ => ?_
  · exact fun p hp => by simpa [add_comm] using hp
  · exact fun p hp => by simpa [add_comm] using hp
  · exact fun p _ => p.swap_swap
  · exact fun p _ => p.swap_swap
  simp only [component_placeSeries, Prod.fst_swap, Prod.snd_swap]
  exact commute_placeHom f hf f' hf' hd _ _

/-- Side by side union of series. -/
noncomputable def tensorSeries {p q : ℕ} (X : Series K p) (Y : Series K q) : Series K (p + q) :=
  placeSeries K (Fin.castAdd q) (Fin.castAdd_injective p q) X *
    placeSeries K (Fin.natAdd p) (Fin.natAdd_injective q p) Y

theorem component_tensorSeries {p q : ℕ} (X : Series K p) (Y : Series K q) (d : ℕ) :
    GradedCompletion.component (degreePart K (p + q)) d (tensorSeries X Y) =
      ∑ ij ∈ Finset.antidiagonal d, tensor K (GradedCompletion.component (degreePart K p) ij.1 X)
        (GradedCompletion.component (degreePart K q) ij.2 Y) := by
  rw [tensorSeries, GradedCompletion.component_mul]
  refine Finset.sum_congr rfl fun ij _ => ?_
  rw [component_placeSeries, component_placeSeries, tensor_apply]

/-- Joining respects side by side unions of series. -/
theorem rewordSeries_tensorSeries {p q p' q' : ℕ} {g : Fin p' → List (Fin p)}
    {h : Fin q' → List (Fin q)} (hg : IsRewiring g) (hh : IsRewiring h) (X : Series K p)
    (Y : Series K q) :
    rewordSeries K (sumRewire g h) (isRewiring_sumRewire hg hh) (tensorSeries X Y) =
      tensorSeries (rewordSeries K g hg X) (rewordSeries K h hh Y) := by
  refine GradedCompletion.ext fun d => ?_
  simp only [component_rewordSeries, component_tensorSeries, map_sum, reword_tensor hg hh]

theorem rewordSeries_id (X : Series K n) :
    rewordSeries K (fun i => [i]) (IsRewiring.refl n) X = X := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_rewordSeries, reword_id']

theorem rewordSeries_rewordSeries {g : Fin m → List (Fin n)} (hg : IsRewiring g)
    {h : Fin k → List (Fin m)} (hh : IsRewiring h) (X : Series K n) :
    rewordSeries K h hh (rewordSeries K g hg X) =
      rewordSeries K (fun r => (h r).flatMap g) (hg.comp hh) X := by
  refine GradedCompletion.ext fun d => ?_
  simp only [component_rewordSeries, reword_reword']

/-- The product is the side by side union with the strands joined in pairs. -/
theorem mul_eq_rewordSeries_tensorSeries (X Y : Series K n) :
    X * Y = rewordSeries K (mergeRewire n) (isRewiring_mergeRewire n) (tensorSeries X Y) := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_rewordSeries, component_tensorSeries, map_sum, GradedCompletion.component_mul]
  exact Finset.sum_congr rfl fun ij _ => mul_eq_reword_tensor _ _

end ArrowAlgebra

namespace ArrowSpace

open ArrowAlgebra

variable (K : Type*) [Field K] (o : Bool) {n m : ℕ}

/-- A series on strands inserted in a frame, degree by degree. -/
noncomputable def fillSeries (F : Diagram Unit) (X : Series K n) (d : ℕ) : Raw K o :=
  fill K o F (GradedCompletion.component (degreePart K n) d X)

/-- Joining strands is joining slots. -/
theorem fillSeries_regroup {F : Diagram Unit} (hF : F.IsFrame m) {g : Fin m → List (Fin n)}
    (hg : IsRewiring g) (X : Series K n) :
    fillSeries K o (F.regroup g) X = fillSeries K o F (rewordSeries K g hg X) := by
  funext d
  rw [fillSeries, fillSeries, component_rewordSeries, fill_regroup K o hF hg]

/-- Two frames side by side receive series side by side. -/
theorem fillSeries_juxt {p q : ℕ} {F₁ F₂ : Diagram Unit} (h₁ : F₁.IsFrame p)
    (h₂ : F₂.IsFrame q) (X : Series K p) (Y : Series K q) :
    fillSeries K o (Diagram.juxt F₁ F₂) (tensorSeries X Y) =
      juxtSeries K o (fillSeries K o F₁ X) (fillSeries K o F₂ Y) := by
  funext d
  simp only [fillSeries, juxtSeries, component_tensorSeries, map_sum, fill_juxt K o h₁ h₂]

/-- The action of a wiring diagram on an inserted series. -/
theorem fillSeries_rewire {F : Diagram Unit} (hF : F.IsFrame n) {ins : List (List Bool)}
    {out : List Bool} (W : WiringDiagram ins out) (X : Series K n) :
    fillSeries K o (Diagram.rewire W F) X = fun i => rewire K o W (fillSeries K o F X i) :=
  funext fun _ => fill_rewire K o hF W _

/-- Changing the boxes on some slots without changing their image in a frame with merged slots
does not change an inserted series. -/
theorem fillSeries_local {p r k k' : ℕ} {F : Diagram Unit} (hF : F.IsFrame (p + r))
    {g : Fin p → List (Fin k)} (hg : IsRewiring g) {g' : Fin p → List (Fin k')}
    (hg' : IsRewiring g') {X : Series K k} {X' : Series K k'}
    (h : rewordSeries K g hg X = rewordSeries K g' hg' X') (Y : Series K r) :
    fillSeries K o (F.regroup (sumRewire g fun i : Fin r => [i])) (tensorSeries X Y) =
      fillSeries K o (F.regroup (sumRewire g' fun i : Fin r => [i])) (tensorSeries X' Y) := by
  rw [fillSeries_regroup K o hF (isRewiring_sumRewire hg (IsRewiring.refl r)),
    fillSeries_regroup K o hF (isRewiring_sumRewire hg' (IsRewiring.refl r)),
    rewordSeries_tensorSeries hg (IsRewiring.refl r),
    rewordSeries_tensorSeries hg' (IsRewiring.refl r), h]

end ArrowSpace

end WFoamB
