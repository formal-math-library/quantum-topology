/-
Isotopies of bands for the stacking product of framed links in a thickened surface.
-/
import Canon.Lemmas.Skein.Stack

/-!
# Stacking framed links: isotopies of bands

The stack of two framed links `L`, `L'` in a thickened surface `F × ℝ` is the union of `L` pushed
to positive heights by `Skein.Height.up` and of `L'` pushed to negative heights by
`Skein.Height.down`.  This file proves that the stack is a framed link and, with explicit
isotopies of bands (`Skein.FramedLink.BandIsotopic`), that stacking is compatible with isotopies
of bands in each factor, is associative up to an isotopy of bands, and has the empty link as a
two-sided unit up to an isotopy of bands.  The statements are about framed links with prescribed
underlying sets, so that they apply to any definition of the stack as a framed link.

## Main statements

* `Skein.FramedLink.exists_bands_stack`: the stack of two framed links is swept out by a band
  family.
* `Skein.FramedLink.bandIsotopic_stack_left`, `Skein.FramedLink.bandIsotopic_stack_right`:
  an isotopy of bands of one factor gives an isotopy of bands of the stack.
* `Skein.FramedLink.bandIsotopic_heightChange`: the images of a framed link under two height
  changes with positive derivative are joined by an isotopy of bands.
* `Skein.FramedLink.bandIsotopic_up`, `Skein.FramedLink.bandIsotopic_down`: a framed link pushed
  up or down is joined to the link itself by an isotopy of bands.
* `Skein.FramedLink.bandIsotopic_stack_assoc`: the two ways of stacking three framed links are
  joined by an isotopy of bands.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

open Height

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

section Families

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Two jointly smooth families of bands, put together, form a jointly smooth family. -/
theorem contMDiff_append_family {n n' : ℕ} {G : ℝ → Fin n → ℝ × ℝ → M}
    {G' : ℝ → Fin n' → ℝ × ℝ → M}
    (hG : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => G p.1 i p.2)
    (hG' : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => G' p.1 i p.2)
    (i : Fin (n + n')) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => Fin.append (G p.1) (G' p.1) i p.2 := by
  induction i using Fin.addCases with
  | left i => simpa only [Fin.append_left] using hG i
  | right j => simpa only [Fin.append_right] using hG' j

/-- A band that does not depend on the parameter is a jointly smooth family. -/
theorem contMDiff_const_family {b : ℝ × ℝ → M} (hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ b) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => b p.2 :=
  hb.comp contDiff_snd.contMDiff

end Families

/-- Two families of bands pushed by height changes without a common value sweep out disjoint
sets. -/
theorem disjoint_bandSet_prodMap_id {F : Type*} {n n' : ℕ} (b : Fin n → ℝ × ℝ → F × ℝ)
    (b' : Fin n' → ℝ × ℝ → F × ℝ) {h h' : ℝ → ℝ} (hne : ∀ s t, h s ≠ h' t) :
    Disjoint (bandSet fun i p => ((b i p).1, h (b i p).2))
      (bandSet fun i p => ((b' i p).1, h' (b' i p).2)) := by
  rw [Set.disjoint_left]
  rintro x ⟨i, s, t, -, rfl⟩ ⟨j, s', t', -, he⟩
  exact hne _ _ (congrArg Prod.snd he).symm

variable {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

namespace FramedLink

/-- The stack of two framed links in `F × ℝ`, the first pushed up and the second pushed down, is
swept out by a band family: it is a framed link. -/
theorem exists_bands_stack (L L' : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
    ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → F × ℝ), IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b ∧
      Prod.map id up '' (L : Set (F × ℝ)) ∪ Prod.map id down '' (L' : Set (F × ℝ)) =
        bandSet b := by
  obtain ⟨n, b, hb, hL⟩ := L.exists_bands
  obtain ⟨n', b', hb', hL'⟩ := L'.exists_bands
  refine ⟨n + n', _, hb.stack hb', ?_⟩
  rw [bandSet_stack, ← hL, ← hL']
  rfl

/-- An isotopy of bands of the upper factor gives an isotopy of bands of the stack: if `L₁` and
`L₁'` are joined by an isotopy of bands, so are framed links `S` and `S'` whose underlying sets
are the stacks of `L₁`, `L₂` and of `L₁'`, `L₂`. -/
theorem bandIsotopic_stack_left {L₁ L₁' L₂ S S' : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (h : L₁.BandIsotopic L₁')
    (hS : (S : Set (F × ℝ)) = Prod.map id up '' (L₁ : Set (F × ℝ)) ∪
      Prod.map id down '' (L₂ : Set (F × ℝ)))
    (hS' : (S' : Set (F × ℝ)) = Prod.map id up '' (L₁' : Set (F × ℝ)) ∪
      Prod.map id down '' (L₂ : Set (F × ℝ))) :
    S.BandIsotopic S' := by
  obtain ⟨n, G, hG, hband, h0, h1⟩ := h
  obtain ⟨n', b', hb', hL'⟩ := L₂.exists_bands
  refine ⟨n + n', fun u => Fin.append (fun i p => ((G u i p).1, up (G u i p).2))
    fun i p => ((b' i p).1, down (b' i p).2), ?_, fun u hu => (hband u hu).stack hb', ?_, ?_⟩
  · exact contMDiff_append_family (G := fun u i p => ((G u i p).1, up (G u i p).2))
      (G' := fun _ i p => ((b' i p).1, down (b' i p).2))
      (fun i => contMDiff_prodMap_id_comp contDiff_up (hG i))
      fun i => contMDiff_const_family (contMDiff_prodMap_id_comp contDiff_down (hb'.1 i))
  · rw [hS, bandSet_stack, ← h0, ← hL']
    rfl
  · rw [hS', bandSet_stack, ← h1, ← hL']
    rfl

/-- An isotopy of bands of the lower factor gives an isotopy of bands of the stack: if `L₂` and
`L₂'` are joined by an isotopy of bands, so are framed links `S` and `S'` whose underlying sets
are the stacks of `L₁`, `L₂` and of `L₁`, `L₂'`. -/
theorem bandIsotopic_stack_right {L₁ L₂ L₂' S S' : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (h : L₂.BandIsotopic L₂')
    (hS : (S : Set (F × ℝ)) = Prod.map id up '' (L₁ : Set (F × ℝ)) ∪
      Prod.map id down '' (L₂ : Set (F × ℝ)))
    (hS' : (S' : Set (F × ℝ)) = Prod.map id up '' (L₁ : Set (F × ℝ)) ∪
      Prod.map id down '' (L₂' : Set (F × ℝ))) :
    S.BandIsotopic S' := by
  obtain ⟨n', G, hG, hband, h0, h1⟩ := h
  obtain ⟨n, b, hb, hL⟩ := L₁.exists_bands
  refine ⟨n + n', fun u => Fin.append (fun i p => ((b i p).1, up (b i p).2))
    fun i p => ((G u i p).1, down (G u i p).2), ?_, fun u hu => hb.stack (hband u hu), ?_, ?_⟩
  · exact contMDiff_append_family (G := fun _ i p => ((b i p).1, up (b i p).2))
      (G' := fun u i p => ((G u i p).1, down (G u i p).2))
      (fun i => contMDiff_const_family (contMDiff_prodMap_id_comp contDiff_up (hb.1 i)))
      fun i => contMDiff_prodMap_id_comp contDiff_down (hG i)
  · rw [hS, bandSet_stack, ← h0, ← hL]
    rfl
  · rw [hS', bandSet_stack, ← h1, ← hL]
    rfl

/-- Changing heights by two functions with positive derivative gives framed links joined by an
isotopy of bands: if the underlying sets of `S` and `S'` are the images of the framed link `L`
under `(x, t) ↦ (x, h₀ t)` and `(x, t) ↦ (x, h₁ t)`, then `S` and `S'` are joined by an isotopy
of bands, which moves the heights along the clamped straight line from `h₀` to `h₁`. -/
theorem bandIsotopic_heightChange {L S S' : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)} {h₀ h₁ : ℝ → ℝ}
    (hh₀ : ContDiff ℝ ∞ h₀) (hd₀ : ∀ t, 0 < deriv h₀ t) (hh₁ : ContDiff ℝ ∞ h₁)
    (hd₁ : ∀ t, 0 < deriv h₁ t)
    (hS : (S : Set (F × ℝ)) = Prod.map id h₀ '' (L : Set (F × ℝ)))
    (hS' : (S' : Set (F × ℝ)) = Prod.map id h₁ '' (L : Set (F × ℝ))) :
    S.BandIsotopic S' := by
  obtain ⟨n, b, hb, hL⟩ := L.exists_bands
  refine ⟨n, fun u i p => ((b i p).1, mix h₀ h₁ u (b i p).2), fun i => ?_, fun u _ => ?_, ?_, ?_⟩
  · exact contMDiff_family_vector (contDiff_mix hh₀ hh₁) (contMDiff_const_family (hb.1 i))
  · exact hb.prodMap_id (contDiff_mix_apply hh₀ hh₁ u)
      (deriv_mix_pos (hh₀.differentiable (by simp)) (hh₁.differentiable (by simp)) hd₀ hd₁ u)
  · have h0 : (fun i p => ((b i p).1, mix h₀ h₁ 0 (b i p).2)) =
        fun (i : Fin n) p => Prod.map id h₀ (b i p) := by
      funext i p
      rw [mix_zero]
      rfl
    beta_reduce
    rw [hS, h0, bandSet_comp, ← hL]
    rfl
  · have h1 : (fun i p => ((b i p).1, mix h₀ h₁ 1 (b i p).2)) =
        fun (i : Fin n) p => Prod.map id h₁ (b i p) := by
      funext i p
      rw [mix_one]
      rfl
    beta_reduce
    rw [hS', h1, bandSet_comp, ← hL]
    rfl

/-- A framed link pushed up is joined to the link itself by an isotopy of bands.  With the empty
link as lower factor, this is the right unit law of stacking. -/
theorem bandIsotopic_up {L S : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hS : (S : Set (F × ℝ)) = Prod.map id up '' (L : Set (F × ℝ))) : S.BandIsotopic L :=
  bandIsotopic_heightChange (L := L) contDiff_up deriv_up_pos contDiff_id deriv_id_pos hS
    (by simp)

/-- A framed link pushed down is joined to the link itself by an isotopy of bands.  With the
empty link as upper factor, this is the left unit law of stacking. -/
theorem bandIsotopic_down {L S : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hS : (S : Set (F × ℝ)) = Prod.map id down '' (L : Set (F × ℝ))) : S.BandIsotopic L :=
  bandIsotopic_heightChange (L := L) contDiff_down deriv_down_pos contDiff_id deriv_id_pos hS
    (by simp)

/-- Stacking is associative up to an isotopy of bands: if the underlying set of `S` is the stack
of the stack of `L₁`, `L₂` with `L₃`, and the underlying set of `S'` is the stack of `L₁` with
the stack of `L₂`, `L₃`, then `S` and `S'` are joined by an isotopy of bands.  The isotopy moves
the three links by the height changes `Skein.Height.assocTop`, `Skein.Height.assocMid` and
`Skein.Height.assocBot`, whose ranges stay separated at every time. -/
theorem bandIsotopic_stack_assoc {L₁ L₂ L₃ S S' : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hS : (S : Set (F × ℝ)) = Prod.map id up '' (Prod.map id up '' (L₁ : Set (F × ℝ)) ∪
      Prod.map id down '' (L₂ : Set (F × ℝ))) ∪ Prod.map id down '' (L₃ : Set (F × ℝ)))
    (hS' : (S' : Set (F × ℝ)) = Prod.map id up '' (L₁ : Set (F × ℝ)) ∪
      Prod.map id down '' (Prod.map id up '' (L₂ : Set (F × ℝ)) ∪
        Prod.map id down '' (L₃ : Set (F × ℝ)))) :
    S.BandIsotopic S' := by
  obtain ⟨n₁, b₁, hb₁, hL₁⟩ := L₁.exists_bands
  obtain ⟨n₂, b₂, hb₂, hL₂⟩ := L₂.exists_bands
  obtain ⟨n₃, b₃, hb₃, hL₃⟩ := L₃.exists_bands
  have htop : ∀ u, ContDiff ℝ ∞ (assocTop u) := fun u =>
    contDiff_mix_apply (contDiff_up.comp contDiff_up) contDiff_up u
  have hmid : ∀ u, ContDiff ℝ ∞ (assocMid u) := fun u =>
    contDiff_mix_apply (contDiff_up.comp contDiff_down) (contDiff_down.comp contDiff_up) u
  have hbot : ∀ u, ContDiff ℝ ∞ (assocBot u) := fun u =>
    contDiff_mix_apply contDiff_down (contDiff_down.comp contDiff_down) u
  have hset : ∀ u, bandSet (Fin.append (Fin.append
      (fun i p => ((b₁ i p).1, assocTop u (b₁ i p).2))
      (fun i p => ((b₂ i p).1, assocMid u (b₂ i p).2)))
      (fun i p => ((b₃ i p).1, assocBot u (b₃ i p).2))) =
      Prod.map id (assocTop u) '' (L₁ : Set (F × ℝ)) ∪
        Prod.map id (assocMid u) '' (L₂ : Set (F × ℝ)) ∪
        Prod.map id (assocBot u) '' (L₃ : Set (F × ℝ)) := by
    intro u
    rw [bandSet_append, bandSet_append]
    have e₁ := bandSet_comp (Prod.map (id : F → F) (assocTop u)) b₁
    have e₂ := bandSet_comp (Prod.map (id : F → F) (assocMid u)) b₂
    have e₃ := bandSet_comp (Prod.map (id : F → F) (assocBot u)) b₃
    rw [← hL₁] at e₁
    rw [← hL₂] at e₂
    rw [← hL₃] at e₃
    exact congrArg₂ _ (congrArg₂ _ e₁ e₂) e₃
  refine ⟨n₁ + n₂ + n₃, fun u => Fin.append (Fin.append
      (fun i p => ((b₁ i p).1, assocTop u (b₁ i p).2))
      (fun i p => ((b₂ i p).1, assocMid u (b₂ i p).2)))
      (fun i p => ((b₃ i p).1, assocBot u (b₃ i p).2)), ?_, fun u _ => ?_, ?_, ?_⟩
  · refine contMDiff_append_family
      (G := fun u => Fin.append (fun i p => ((b₁ i p).1, assocTop u (b₁ i p).2))
        (fun i p => ((b₂ i p).1, assocMid u (b₂ i p).2)))
      (G' := fun u i p => ((b₃ i p).1, assocBot u (b₃ i p).2))
      (contMDiff_append_family (G := fun u i p => ((b₁ i p).1, assocTop u (b₁ i p).2))
        (G' := fun u i p => ((b₂ i p).1, assocMid u (b₂ i p).2)) (fun i => ?_) fun i => ?_)
      fun i => ?_
    · exact contMDiff_family_vector contDiff_assocTop (contMDiff_const_family (hb₁.1 i))
    · exact contMDiff_family_vector contDiff_assocMid (contMDiff_const_family (hb₂.1 i))
    · exact contMDiff_family_vector contDiff_assocBot (contMDiff_const_family (hb₃.1 i))
  · refine (hb₁.append_prodMap_id hb₂ (htop u) (deriv_assocTop_pos u) (hmid u)
      (deriv_assocMid_pos u) (assocTop_ne_assocMid u)).append
      (hb₃.prodMap_id (hbot u) (deriv_assocBot_pos u)) ?_
    rw [bandSet_append, Set.disjoint_union_left]
    exact ⟨disjoint_bandSet_prodMap_id b₁ b₃ (assocTop_ne_assocBot u),
      disjoint_bandSet_prodMap_id b₂ b₃ (assocMid_ne_assocBot u)⟩
  · rw [hS, hset, Set.image_union, Set.image_image, Set.image_image]
    have e₁ : Prod.map (id : F → F) (assocTop 0) = fun x => Prod.map id up (Prod.map id up x) := by
      funext ⟨x, t⟩
      exact Prod.ext rfl (assocTop_zero t)
    have e₂ : Prod.map (id : F → F) (assocMid 0) =
        fun x => Prod.map id up (Prod.map id down x) := by
      funext ⟨x, t⟩
      exact Prod.ext rfl (assocMid_zero t)
    have e₃ : Prod.map (id : F → F) (assocBot 0) = Prod.map id down := by
      funext ⟨x, t⟩
      exact Prod.ext rfl (assocBot_zero t)
    rw [e₁, e₂, e₃]
  · rw [hS', hset, Set.image_union, Set.image_image, Set.image_image, Set.union_assoc]
    have e₁ : Prod.map (id : F → F) (assocTop 1) = Prod.map id up := by
      funext ⟨x, t⟩
      exact Prod.ext rfl (assocTop_one t)
    have e₂ : Prod.map (id : F → F) (assocMid 1) =
        fun x => Prod.map id down (Prod.map id up x) := by
      funext ⟨x, t⟩
      exact Prod.ext rfl (assocMid_one t)
    have e₃ : Prod.map (id : F → F) (assocBot 1) =
        fun x => Prod.map id down (Prod.map id down x) := by
      funext ⟨x, t⟩
      exact Prod.ext rfl (assocBot_one t)
    rw [e₁, e₂, e₃]

end FramedLink

end Skein
