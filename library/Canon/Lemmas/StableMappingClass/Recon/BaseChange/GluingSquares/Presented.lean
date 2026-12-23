/-
Points of the moduli spaces presented in part of a surface.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Maps.Stabilisation
import Canon.Lemmas.StableMappingClass.Moduli.Maps.Unstable
import Canon.Lemmas.StableMappingClass.Recon.Detection.StarGroup
import Canon.Lemmas.StableMappingClass.Recon.GraphGlue.Presented
import Canon.Lemmas.StableMappingClass.Recon.GraphSum.Labelled

/-!
# Presentations in parts of a surface

To compare two gluings with the same value, both are presented in one surface: the curves glued
lie in parts of the surface of the glued curve.

## Main definitions

* `StableMappingClass.Recon.IsPresentedIn`: a point presented in a part of a surface.

## Main results

* `IsPresentedIn.eq`, `IsPresentedIn.genus_eq`: the presentation determines the point.
* `IsPresentedIn.mem_of_mem`: a presented curve is connected.
* `IsGluingHomeomorph.presentedIn_relabel`, `presentedIn_glueNonsep`, `presentedIn_labelGlue`:
  the laws of the gluing maps.
* `IsGluingHomeomorph.exists_presentedIn_of_glueNonsep`, `exists_presentedIn_of_labelGlue`: the
  curves glued lie in a presented gluing.
-/

open Function Set Topology AlgebraicTopology StableMappingClass.Moduli
open scoped Manifold

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}} {e : ∀ g n, M.space g n ≃ₜ StableNodalCurve.Moduli g n}
  {g n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

variable (M e) in
/-- The point is presented in the part `U` of the surface by the pairs `P` and the marks `m`: a
holomorphic open embedding with range `U` carries nodes and marks of a curve of its class to
these. -/
def IsPresentedIn (x : M.space g n) (P : Set (Sym2 X)) (m : Fin n → X) (U : Set X) : Prop :=
  ∃ C : StableNodalCurve g n, e g n x = .mk C ∧ ∃ i : C.carrier → X,
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) i ∧ IsOpenEmbedding i ∧ range i = U ∧
      Sym2.map i '' C.nodePairs = P ∧ ∀ j, i (C.mark j) = m j

namespace IsPresentedIn

variable {x : M.space g n} {P P' : Set (Sym2 X)} {m m' : Fin n → X} {U U' : Set X}

/-- Equal data present the same point. -/
theorem congr (h : IsPresentedIn M e x P m U) (hP : P = P') (hm : ∀ j, m j = m' j) (hU : U = U') :
    IsPresentedIn M e x P' m' U' := by
  obtain rfl := funext hm
  subst hP hU
  exact h

/-- The part is open. -/
theorem isOpen (h : IsPresentedIn M e x P m U) : IsOpen U := by
  obtain ⟨C, -, i, -, hio, hr, -⟩ := h
  exact hr ▸ hio.isOpen_range

/-- The pairs lie in the part. -/
theorem subset_sym2 (h : IsPresentedIn M e x P m U) : P ⊆ U.sym2 := by
  obtain ⟨C, -, i, -, -, rfl, rfl, -⟩ := h
  rw [← image_univ, sym2_image, sym2_univ]
  exact image_mono (subset_univ _)

/-- The marks lie in the part. -/
theorem mark_mem (h : IsPresentedIn M e x P m U) (j : Fin n) : m j ∈ U := by
  obtain ⟨C, -, i, -, -, rfl, -, hm⟩ := h
  exact hm j ▸ mem_range_self _

/-- A pair has two different points. -/
theorem ne_of_mem (h : IsPresentedIn M e x P m U) {u v : X} (hz : s(u, v) ∈ P) : u ≠ v := by
  obtain ⟨C, -, i, -, hio, -, rfl, -⟩ := h
  obtain ⟨z, hz, hzuv⟩ := hz
  intro huv
  refine not_isDiag_of_mem_nodePairs hz ((Sym2.isDiag_map hio.injective).1 ?_)
  rw [hzuv]
  exact Sym2.mk_isDiag_iff.2 huv

/-- The marks are off the pairs. -/
theorem mark_notMem (h : IsPresentedIn M e x P m U) {z : Sym2 X} (hz : z ∈ P) (j : Fin n) :
    m j ∉ z := by
  obtain ⟨C, -, i, -, hio, -, rfl, hm⟩ := h
  obtain ⟨w, hw, rfl⟩ := hz
  intro hj
  obtain ⟨u, hu, huj⟩ := Sym2.mem_map.1 hj
  obtain rfl := hio.injective (huj.trans (hm j).symm)
  exact mark_notMem_branchSet C j (mem_branchSet_iff.2 ⟨w, hw, hu⟩)

/-- The type is stable. -/
theorem two_lt (h : IsPresentedIn M e x P m U) : 2 < 2 * g + n := by
  obtain ⟨C, -⟩ := h
  by_contra hlt
  exact (isEmpty_moduli_of_le_two (g := g) (n := n) (not_lt.1 hlt)).false (.mk C)

/-- **A presented curve is connected**: a part cut off without cutting a pair is empty or
everything. -/
theorem mem_of_mem (h : IsPresentedIn M e x P m U) {V : Set X} (hV : IsOpen V)
    (hV' : IsOpen (U \ V)) (hP : ∀ u v, s(u, v) ∈ P → (u ∈ V ↔ v ∈ V)) {u v : X} (hu : u ∈ U)
    (huV : u ∈ V) (hv : v ∈ U) : v ∈ V := by
  classical
  obtain ⟨C, -, i, -, hio, rfl, rfl, -⟩ := h
  have hcl : IsClopen (i ⁻¹' V) := by
    refine ⟨⟨?_⟩, hV.preimage hio.continuous⟩
    convert hV'.preimage hio.continuous using 1
    ext y
    simp
  obtain ⟨u, rfl⟩ := hu
  obtain ⟨v, rfl⟩ := hv
  refine (?_ : v ∈ i ⁻¹' V)
  rw [eq_univ_of_nodePairs_subset C hcl ⟨u, huV⟩ fun z hz a ha haV b hb => ?_]
  · trivial
  · rcases eq_or_ne a b with rfl | hab
    · exact haV
    · obtain rfl := (Sym2.mem_and_mem_iff hab).1 ⟨ha, hb⟩
      exact (hP (i a) (i b) ⟨_, hz, rfl⟩).1 haV

/-- **The presentation determines the point.** -/
theorem eq [RiemannSurface X] {y : M.space g n} (hx : IsPresentedIn M e x P m U)
    (hy : IsPresentedIn M e y P m U) : x = y := by
  obtain ⟨C, hC, i, hi, hio, hir, hiP, him⟩ := hx
  obtain ⟨D, hD, j, hj, hjo, hjr, hjP, hjm⟩ := hy
  have : Nonempty D.carrier := D.connected.toNonempty.map Quot.out
  obtain ⟨φ, hφ⟩ := exists_biholomorph_of_range_eq hi hio hj hjo (hir.trans hjr.symm)
  refine (e g n).injective (hC.trans ((mk_eq_mk_iff.2 ⟨φ, ?_, fun k => ?_⟩).trans hD.symm))
  · refine image_injective.2 (Sym2.map.injective hjo.injective) ?_
    rw [← image_comp, hjP, ← hiP]
    simp [Sym2.map_map, hφ]
  · exact hjo.injective (by rw [hφ, him, hjm])

/-- The pairs and the part determine the genus. -/
theorem genus_eq [RiemannSurface X] {g' n' : ℕ} {y : M.space g' n'} {m' : Fin n' → X}
    (hx : IsPresentedIn M e x P m U) (hy : IsPresentedIn M e y P m' U) : g = g' := by
  obtain ⟨C, -, i, hi, hio, hir, hiP, -⟩ := hx
  obtain ⟨D, -, j, hj, hjo, hjr, hjP, -⟩ := hy
  have : Nonempty D.carrier := D.connected.toNonempty.map Quot.out
  obtain ⟨φ, hφ⟩ := exists_biholomorph_of_range_eq hi hio hj hjo (hir.trans hjr.symm)
  refine genus_eq_of_biholomorph φ (image_injective.2 (Sym2.map.injective hjo.injective) ?_)
  rw [← image_comp, hjP, ← hiP]
  simp [Sym2.map_map, hφ]

end IsPresentedIn

/-- Every point is presented in a surface. -/
theorem exists_isPresentedIn (x : M.space g n) : ∃ C : StableNodalCurve g n,
    IsPresentedIn M e x C.nodePairs C.mark univ := by
  obtain ⟨C, hC⟩ := exists_mk_eq (e g n x)
  exact ⟨C, C, hC.symm, id, mdifferentiable_id, IsOpenEmbedding.id, range_id,
    by simp, fun _ => rfl⟩

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]
  {x : M.space g n} {P : Set (Sym2 Y)} {m : Fin n → Y}

/-- An open embedding carries a presentation into part of the surface. -/
theorem IsPresentedAt.isPresentedIn (hx : IsPresentedAt M e x P m) {f : Y → X}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hfo : IsOpenEmbedding f) :
    IsPresentedIn M e x (Sym2.map f '' P) (f ∘ m) (range f) := by
  obtain ⟨C, hC, φ, hφP, hφm⟩ := hx
  refine ⟨C, hC, f ∘ φ.toEquiv.symm, hf.comp φ.mdifferentiable_invFun,
    hfo.comp (biholHomeomorph φ).symm.isOpenEmbedding, φ.toEquiv.symm.surjective.range_comp f,
    ?_, fun j => by simp [hφm]⟩
  rw [← hφP, ← image_comp]
  simp [Sym2.map_map, comp_def]

/-- A presentation embeds onto any other one. -/
theorem IsPresentedAt.exists_map (hx : IsPresentedAt M e x P m) {Q : Set (Sym2 X)}
    {q : Fin n → X} {U : Set X} (h : IsPresentedIn M e x Q q U) :
    ∃ f : Y → X, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f ∧ IsOpenEmbedding f ∧ range f = U ∧
      Sym2.map f '' P = Q ∧ ∀ j, f (m j) = q j := by
  obtain ⟨C, hC, φ, hφP, hφm⟩ := hx
  obtain ⟨D, hD, i, hi, hio, rfl, rfl, him⟩ := h
  obtain ⟨ψ, hψP, hψm⟩ := mk_eq_mk_iff.1 (hC.symm.trans hD)
  refine ⟨i ∘ ψ.toEquiv ∘ φ.toEquiv, hi.comp (ψ.mdifferentiable_toFun.comp φ.mdifferentiable_toFun),
    hio.comp ((biholHomeomorph ψ).isOpenEmbedding.comp (biholHomeomorph φ).isOpenEmbedding),
    (ψ.toEquiv.surjective.comp φ.toEquiv.surjective).range_comp i, ?_, fun j => ?_⟩
  · rw [← hψP, ← hφP, ← image_comp, ← image_comp]
    simp [Sym2.map_map, comp_def]
  · rw [← him, hψm, hφm]
    rfl

namespace IsGluingHomeomorph

variable (he : IsGluingHomeomorph M e) {g' g₁ n₁ g₂ n₂ : ℕ} {U : Set X}
include he

/-- Relabelling renumbers the marks. -/
theorem presentedIn_relabel {x : M.space g n} {P : Set (Sym2 X)} {m : Fin n → X}
    (hx : IsPresentedIn M e x P m U) (σ : Equiv.Perm (Fin n)) :
    IsPresentedIn M e (M.relabel σ x) P (fun j => m (σ.symm j)) U := by
  obtain ⟨C, hC, i, hi, hio, hr, hP, hm⟩ := hx
  exact ((he.presentedAt_relabel ⟨C, hC, isPresented_self C⟩ σ).isPresentedIn hi hio).congr hP
    (fun j => hm _) hr

/-- Non-separating gluing joins the last two marks. -/
theorem presentedIn_glueNonsep {x : M.space g' (n + 2)} {P : Set (Sym2 X)}
    {m : Fin (n + 2) → X} (hx : IsPresentedIn M e x P m U) (h : g' + 1 = g) :
    IsPresentedIn M e (M.glueNonsep (n := n) h x)
      (P ∪ {s(m (Fin.last n).castSucc, m (Fin.last (n + 1)))})
      (fun j => m j.castSucc.castSucc) U := by
  obtain ⟨C, hC, i, hi, hio, hr, hP, hm⟩ := hx
  refine ((he.presentedAt_glueNonsep ⟨C, hC, isPresented_self C⟩ h).isPresentedIn hi hio).congr
    ?_ (fun j => hm _) hr
  rw [image_union, hP, image_singleton, Sym2.map_mk, hm, hm]

/-- Gluing with labels joins the last marks of two curves in disjoint parts. -/
theorem presentedIn_labelGlue {x₁ : M.space g₁ (n₁ + 1)} {x₂ : M.space g₂ (n₂ + 1)}
    {P₁ P₂ : Set (Sym2 X)} {m₁ : Fin (n₁ + 1) → X} {m₂ : Fin (n₂ + 1) → X} {U₁ U₂ : Set X}
    (h₁ : IsPresentedIn M e x₁ P₁ m₁ U₁) (h₂ : IsPresentedIn M e x₂ P₂ m₂ U₂)
    (hd : Disjoint U₁ U₂) (hg : g₁ + g₂ = g) (l : Fin n₁ ⊕ Fin n₂ ≃ Fin n) :
    IsPresentedIn M e (labelGlue M hg l (x₁, x₂))
      (P₁ ∪ P₂ ∪ {s(m₁ (Fin.last n₁), m₂ (Fin.last n₂))})
      (fun j => Sum.elim (fun a => m₁ a.castSucc) (fun a => m₂ a.castSucc) (l.symm j))
      (U₁ ∪ U₂) := by
  obtain ⟨A, hA, i, hi, hio, hir, hiP, him⟩ := h₁
  obtain ⟨B, hB, j, hj, hjo, hjr, hjP, hjm⟩ := h₂
  have hf : IsOpenEmbedding (Sum.elim i j) :=
    .of_continuous_injective_isOpenMap (hio.continuous.sumElim hjo.continuous)
      (hio.injective.sumElim hjo.injective fun a b hab =>
        disjoint_left.1 hd (hir ▸ mem_range_self a) (hab ▸ hjr ▸ mem_range_self b))
      (hio.isOpenMap.sumElim hjo.isOpenMap)
  refine ((he.presentedAt_relabel (he.presentedAt_glueSep ⟨A, hA, isPresented_self A⟩
    ⟨B, hB, isPresented_self B⟩ hg (card_labels l)) (labelPerm l)).isPresentedIn
      (mdifferentiable_sumElim hi hj) hf).congr ?_ (fun k => ?_)
      (by rw [Sum.elim_range, hir, hjr])
  · rw [image_union, image_union, ← image_comp, ← image_comp, image_singleton, Sym2.map_mk]
    simp only [comp_def, Sym2.map_map, Sum.elim_inl, Sum.elim_inr, hiP, hjP, him, hjm]
  · obtain ⟨t, rfl⟩ := l.surjective k
    rcases t with t | t <;> simp [labelPerm, him, hjm]

/-- The curve glued at two of its points lies in a presentation of the gluing. -/
theorem exists_presentedIn_of_glueNonsep {x : M.space g' (n + 2)} {h : g' + 1 = g}
    {P : Set (Sym2 X)} {m : Fin n → X}
    (hx : IsPresentedIn M e (M.glueNonsep (n := n) h x) P m U) :
    ∃ a b, s(a, b) ∈ P ∧
      IsPresentedIn M e x (P \ {s(a, b)}) (Fin.snoc (Fin.snoc m a : Fin (n + 1) → X) b) U := by
  obtain ⟨C₀, hC₀⟩ := exists_isPresentedAt (M := M) (e := e) x
  obtain ⟨f, hf, hfo, hfr, hfP, hfm⟩ := (he.presentedAt_glueNonsep hC₀ h).exists_map hx
  rw [image_union, image_singleton, Sym2.map_mk] at hfP
  have hp := (hC₀.isPresentedIn hf hfo).congr rfl (m' := f ∘ C₀.mark) (fun _ => rfl) hfr
  refine ⟨f (C₀.mark (Fin.last n).castSucc), f (C₀.mark (Fin.last (n + 1))),
    hfP ▸ Or.inr rfl, hp.congr ?_ (fun j => ?_) rfl⟩
  · rw [← hfP, union_sdiff_right, sdiff_singleton_eq_self]
    exact fun hmem => hp.mark_notMem hmem _ (Sym2.mem_mk_right _ _)
  · induction j using Fin.lastCases with
    | last => simp
    | cast j =>
      induction j using Fin.lastCases with
      | last => simp
      | cast j => simpa using hfm j

/-- The curves glued lie in a presentation of the gluing, in complementary parts. -/
theorem exists_presentedIn_of_labelGlue {x₁ : M.space g₁ (n₁ + 1)} {x₂ : M.space g₂ (n₂ + 1)}
    {hg : g₁ + g₂ = g} {l : Fin n₁ ⊕ Fin n₂ ≃ Fin n} {P : Set (Sym2 X)} {m : Fin n → X}
    (hx : IsPresentedIn M e (labelGlue M hg l (x₁, x₂)) P m U) :
    ∃ (a b : X) (V₁ V₂ : Set X) (P₁ P₂ : Set (Sym2 X)), Disjoint V₁ V₂ ∧ V₁ ∪ V₂ = U ∧
      P₁ ∪ P₂ ∪ {s(a, b)} = P ∧
      IsPresentedIn M e x₁ P₁ (Fin.snoc (fun i => m (l (Sum.inl i))) a) V₁ ∧
      IsPresentedIn M e x₂ P₂ (Fin.snoc (fun i => m (l (Sum.inr i))) b) V₂ := by
  obtain ⟨A, hA⟩ := exists_isPresentedAt (M := M) (e := e) x₁
  obtain ⟨B, hB⟩ := exists_isPresentedAt (M := M) (e := e) x₂
  obtain ⟨f, hf, hfo, hfr, hfP, hfm⟩ := (he.presentedAt_relabel
    (he.presentedAt_glueSep hA hB hg (card_labels l)) (labelPerm l)).exists_map hx
  rw [image_union, image_union, image_singleton, Sym2.map_mk, ← image_comp, ← image_comp,
    ← Sym2.map_comp, ← Sym2.map_comp] at hfP
  have hl := hA.isPresentedIn (f := f ∘ Sum.inl)
    (hf.comp ((ContMDiff.inl (n := 1)).mdifferentiable one_ne_zero))
    (hfo.comp IsOpenEmbedding.inl)
  have hr := hB.isPresentedIn (f := f ∘ Sum.inr)
    (hf.comp ((ContMDiff.inr (n := 1)).mdifferentiable one_ne_zero))
    (hfo.comp IsOpenEmbedding.inr)
  refine ⟨f (Sum.inl (A.mark (Fin.last n₁))), f (Sum.inr (B.mark (Fin.last n₂))), _, _, _, _,
    ?_, ?_, hfP, hl.congr rfl (fun i => ?_) rfl, hr.congr rfl (fun i => ?_) rfl⟩
  · rw [range_comp, range_comp]
    exact disjoint_image_of_injective hfo.injective isCompl_range_inl_range_inr.disjoint
  · rw [range_comp, range_comp, ← image_union, range_inl_union_range_inr, image_univ, hfr]
  · induction i using Fin.lastCases with
    | last => simp
    | cast i => simpa [labelPerm] using hfm (l (Sum.inl i))
  · induction i using Fin.lastCases with
    | last => simp
    | cast i => simpa [labelPerm] using hfm (l (Sum.inr i))

end IsGluingHomeomorph

end StableMappingClass.Recon
