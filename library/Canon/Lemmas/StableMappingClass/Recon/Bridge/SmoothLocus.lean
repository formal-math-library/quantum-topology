/-
The complement of the boundary is the space of smooth curves.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.BoundaryPoints

/-!
# The smooth locus

A gluing of stable curves along a pair of marked points has a node, so the boundary of
Deligne–Mumford data consists of the curves with a node.  Forgetting a point of a smooth curve
gives a smooth curve, so it keeps the complement of the boundary; so does relabelling.

## Main results

* `StableMappingClass.Recon.nodes_ne_zero_of_mem_boundary`: boundary points have nodes.
* `StableMappingClass.Recon.forget_notMem_boundary`: forgetting keeps the smooth locus.
* `StableMappingClass.Recon.relabel_notMem_boundary`: so does relabelling.
-/

open Function Set StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {g n : ℕ}

/-- A curve glued along a pair has a node. -/
theorem nodes_ne_zero_of_isGluing {ι : Type} {gs ns : ι → ℕ}
    {Cs : ∀ v, StableNodalCurve (gs v) (ns v)} {joins : Set (Sym2 (Σ v, Fin (ns v)))}
    {leg : Fin n → Σ v, Fin (ns v)} {C : StableNodalCurve g n} (h : C.IsGluing Cs joins leg)
    (hj : joins.Nonempty) : C.nodes ≠ 0 := by
  obtain ⟨-, i, -, -, hP, -⟩ := h
  intro h0
  rw [nodePairs_eq_empty h0] at hP
  obtain ⟨z, hz⟩ := hj
  exact (hP.ge (Or.inr (mem_image_of_mem _ hz))).elim

/-- Relabelling keeps the number of nodes. -/
theorem nodes_eq_of_isGluing_relabel {C D : StableNodalCurve g n} {σ : Equiv.Perm (Fin n)}
    (h : D.IsGluing (ι := Unit) (fun _ => C) ∅ fun j => ⟨(), σ.symm j⟩) : D.nodes = C.nodes := by
  obtain ⟨-, i, hi, -, hP, -⟩ := h
  have hP' : D.nodePairs = Sym2.map (i ()) '' C.nodePairs :=
    hP.trans (by rw [image_empty, union_empty]; exact ciSup_unique)
  rw [← ncard_nodePairs D, ← ncard_nodePairs C, hP',
    ncard_image_of_injective _ (Sym2.map.injective (hi ()).2.injective)]

/-- **Boundary points have nodes**, in data whose maps glue curves. -/
theorem nodes_ne_zero_of_mem_boundary (M : ModuliIntersectionData.{1})
    (e : ∀ g n, M.space g n ≃ₜ StableNodalCurve.Moduli g n)
    (hrel : ∀ (g n : ℕ) (σ : Equiv.Perm (Fin n)) (C D : StableNodalCurve g n),
      D.IsGluing (ι := Unit) (fun _ => C) ∅ (fun j => ⟨(), σ.symm j⟩) →
        e g n (M.relabel σ ((e g n).symm (.mk C))) = .mk D)
    (hsep : ∀ (gs ns : Bool → ℕ) (g n : ℕ) (h : gs false + gs true = g)
      (h' : ns false + ns true = n)
      (Cs : ∀ b, StableNodalCurve (gs b) (ns b + 1)) (C : StableNodalCurve g n),
      C.IsGluing Cs {s((⟨false, Fin.last _⟩ : Σ b, Fin (ns b + 1)), ⟨true, Fin.last _⟩)}
          (sepLeg ns h') →
        e g n (M.glueSep h h' ((e _ _).symm (.mk (Cs false)), (e _ _).symm (.mk (Cs true)))) =
          .mk C)
    (hnonsep : ∀ (g g' n : ℕ) (h : g' + 1 = g) (C₀ : StableNodalCurve g' (n + 2))
      (C : StableNodalCurve g n),
      C.IsGluing (ι := Unit) (fun _ => C₀)
        {s(⟨(), (Fin.last n).castSucc⟩, ⟨(), Fin.last (n + 1)⟩)}
        (fun j => ⟨(), j.castSucc.castSucc⟩) →
        e g n (M.glueNonsep h ((e _ _).symm (.mk C₀))) = .mk C)
    {C : StableNodalCurve g n}
    (hC : (e g n).symm (.mk C) ∈ M.toModularGluingData.boundary g n) : C.nodes ≠ 0 := by
  have key : ∀ (σ : Equiv.Perm (Fin n)) (D : StableNodalCurve g n), D.nodes ≠ 0 →
      M.relabel σ ((e g n).symm (.mk D)) = (e g n).symm (.mk C) → C.nodes ≠ 0 := by
    intro σ D hD h
    obtain ⟨D', hD'⟩ := exists_isGluing (isGluingPattern_relabel g σ) fun _ => D
    have h' := hrel g n σ D D' hD'
    rw [h, Homeomorph.apply_symm_apply] at h'
    obtain ⟨f, hf⟩ := mk_eq_mk_iff.1 h'
    obtain ⟨τ, -⟩ := hf.exists_equiv
    rw [Fin.equiv_iff_eq.1 ⟨τ⟩, nodes_eq_of_isGluing_relabel hD']
    exact hD
  simp only [ModularGluingData.boundary, mem_union, mem_iUnion, mem_range] at hC
  rcases hC with ⟨g₁, n₁, g₂, n₂, h, h', σ, ⟨p, q⟩, hpq⟩ | ⟨g', h, σ, p, hp⟩
  · obtain ⟨A, hA⟩ := exists_mk_eq (e _ _ p)
    obtain ⟨B, hB⟩ := exists_mk_eq (e _ _ q)
    let Cs : ∀ b : Bool, StableNodalCurve (cond b g₂ g₁) (cond b n₂ n₁ + 1) := fun b =>
      match b with
      | false => A
      | true => B
    obtain ⟨D, hD⟩ := exists_isGluing
      (isGluingPattern_sep (fun b => cond b g₂ g₁) (fun b => cond b n₂ n₁) h h') Cs
    have hD' := hsep (fun b => cond b g₂ g₁) (fun b => cond b n₂ n₁) g n h h' Cs D hD
    change e g n (M.glueSep h h' ((e g₁ (n₁ + 1)).symm (.mk A), (e g₂ (n₂ + 1)).symm (.mk B))) =
      _ at hD'
    rw [hA, hB, Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply] at hD'
    refine key σ D (nodes_ne_zero_of_isGluing hD (singleton_nonempty _)) ?_
    rw [← hD', Homeomorph.symm_apply_apply]
    exact hpq
  · obtain ⟨A, hA⟩ := exists_mk_eq (e _ _ p)
    obtain ⟨D, hD⟩ := exists_isGluing (isGluingPattern_nonsep h) fun _ => A
    have hD' := hnonsep g g' n h A D hD
    rw [hA, Homeomorph.symm_apply_apply] at hD'
    refine key σ D (nodes_ne_zero_of_isGluing hD (singleton_nonempty _)) ?_
    rw [← hD', Homeomorph.symm_apply_apply]
    exact hp

/-- **Forgetting keeps the smooth locus.** -/
theorem forget_notMem_boundary {M : ModuliIntersectionData.{1}} (hM : M.IsDeligneMumford)
    (hg : 2 < 2 * g + n) {x : M.space g (n + 1)}
    (hx : x ∉ M.toModularGluingData.boundary g (n + 1)) :
    M.forget hg x ∉ M.toModularGluingData.boundary g n := by
  obtain ⟨e, hrel, hsep, hnonsep, -, hforget, -⟩ := hM
  obtain ⟨C', hC'⟩ := exists_mk_eq (e g (n + 1) x)
  have hxC : (e g (n + 1)).symm (.mk C') = x := by rw [hC', Homeomorph.symm_apply_apply]
  have h0 : C'.nodes = 0 := by
    by_contra h
    exact hx (hxC ▸ mem_boundary_of_nodes_ne_zero M e hrel hsep hnonsep C' h)
  obtain ⟨C, -, hC, -, hst⟩ := exists_forget_smooth hg h0
  have h1 := hforget g n hg C' C hst
  rw [hxC] at h1
  intro hmem
  refine nodes_ne_zero_of_mem_boundary M e hrel hsep hnonsep (C := C) ?_ hC
  rw [← h1, Homeomorph.symm_apply_apply]
  exact hmem

/-- Relabelling keeps the smooth curves. -/
theorem relabel_notMem_boundary {M : ModuliIntersectionData.{1}} {g n : ℕ}
    (σ : Equiv.Perm (Fin n)) {x : M.space g n}
    (hx : x ∉ M.toModularGluingData.boundary g n) :
    (M.relabel (g := g) σ).hom x ∉ M.toModularGluingData.boundary g n := fun hmem => hx <| by
  have hmul (τ : Equiv.Perm (Fin n)) : (M.relabel (g := g) σ⁻¹).hom.comp
      (M.relabel (g := g) τ).hom = (M.relabel (g := g) (σ⁻¹ * τ)).hom := by
    rw [M.relabel_mul]
    rfl
  have hx' : (M.relabel (g := g) σ⁻¹).hom ((M.relabel (g := g) σ).hom x) = x := by
    refine (DFunLike.congr_fun (hmul σ) x).trans ?_
    rw [inv_mul_cancel, M.relabel_one]
    rfl
  simp only [ModularGluingData.boundary, Set.mem_union, Set.mem_iUnion, Set.mem_range] at hmem ⊢
  rcases hmem with ⟨g₁, n₁, g₂, n₂, h, h', τ, p, hp⟩ | ⟨g', h, τ, p, hp⟩
  · refine Or.inl ⟨g₁, n₁, g₂, n₂, h, h', σ⁻¹ * τ, p, ?_⟩
    exact ((DFunLike.congr_fun (hmul τ) _).symm.trans
      (congrArg (M.relabel (g := g) σ⁻¹).hom hp)).trans hx'
  · refine Or.inr ⟨g', h, σ⁻¹ * τ, p, ?_⟩
    exact ((DFunLike.congr_fun (hmul τ) _).symm.trans
      (congrArg (M.relabel (g := g) σ⁻¹).hom hp)).trans hx'

end StableMappingClass.Recon
