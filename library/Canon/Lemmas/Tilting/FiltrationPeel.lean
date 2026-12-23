/-
Removing a submodule from the bottom of a filtration with prescribed subquotients.
-/
import Canon.Lemmas.Tilting.Filtration

/-!
# Moving a submodule to the bottom of a filtration

Let `V` be a module with a filtration whose successive quotients belong to a family `W`, and let
`D` be a submodule such that, at the step `N ≤ N'` of the filtration at which `D` enters, `N'`
is the direct sum of `N` and `D`.  Then the filtration can be rearranged so that it passes
through `D`, and `V / D` has a filtration with subquotients in the family.

* `Tilting.IsFiltrationStep.map_of_ker_le`: the image of a step under a linear map whose kernel
  lies in the smaller submodule is a step.
* `Tilting.IsFiltrationStep.sup_of_disjoint`: adding to a step a submodule that meets the
  larger submodule trivially gives a step.
* `Tilting.reflTransGen_isFiltrationStep_peel`: the rearrangement.
* `Tilting.hasFiltration_quotient_of_reflTransGen`: a chain of steps from `D` to the whole module
  is a filtration of the quotient by `D`.
-/

namespace Tilting

variable {A : Type*} [Ring A] {ι : Type*} {W : ι → Type*} [∀ i, AddCommGroup (W i)]
  [∀ i, Module A (W i)]
variable {V : Type*} [AddCommGroup V] [Module A V] {V' : Type*} [AddCommGroup V']
  [Module A V']

/-- The image of a filtration step `N ≤ N'` under a linear map whose kernel lies in `N` is a
filtration step. -/
theorem IsFiltrationStep.map_of_ker_le {f : V →ₗ[A] V'} {N N' : Submodule A V}
    (hk : LinearMap.ker f ≤ N) (h : IsFiltrationStep W N N') :
    IsFiltrationStep W (N.map f) (N'.map f) := by
  obtain ⟨hle, i, ⟨e⟩⟩ := h
  refine ⟨Submodule.map_mono hle, i, ⟨?_⟩⟩
  refine (subquotientEquiv f N N' (N.map f) (N'.map f) rfl fun x _ => ⟨?_, ?_⟩).symm.trans e
  · rintro ⟨n, hn, hnx⟩
    have hmem : x - n ∈ N := hk (by rw [LinearMap.mem_ker, map_sub, hnx, sub_self])
    have := N.add_mem hmem hn
    rwa [sub_add_cancel] at this
  · exact fun hx => Submodule.mem_map_of_mem hx

/-- Adding to both submodules of a filtration step `M ≤ M'` a submodule `D` that meets `M'`
trivially gives a filtration step. -/
theorem IsFiltrationStep.sup_of_disjoint {D M M' : Submodule A V} (hD : Disjoint D M')
    (h : IsFiltrationStep W M M') : IsFiltrationStep W (D ⊔ M) (D ⊔ M') := by
  have h1 : IsFiltrationStep W (M.map D.mkQ) (M'.map D.mkQ) := by
    obtain ⟨hle, i, ⟨e⟩⟩ := h
    refine ⟨Submodule.map_mono hle, i, ⟨?_⟩⟩
    refine (subquotientEquiv D.mkQ M M' (M.map D.mkQ) (M'.map D.mkQ) rfl
      fun x hx => ⟨?_, ?_⟩).symm.trans e
    · rintro ⟨m, hm, hmx⟩
      have hmem : x - m ∈ D := by
        rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub]
        exact sub_eq_zero.2 hmx.symm
      have hzero : x - m = 0 :=
        (Submodule.mem_bot A).1 (hD.le_bot ⟨hmem, M'.sub_mem hx (hle hm)⟩)
      rw [sub_eq_zero.1 hzero]
      exact hm
    · exact fun hx => Submodule.mem_map_of_mem hx
  have h2 := h1.comap D.mkQ (by rw [Submodule.range_mkQ]; exact le_top)
  rwa [Submodule.comap_map_mkQ, Submodule.comap_map_mkQ] at h2

/-- A chain of filtration steps below a submodule `N` remains a chain of filtration steps when
a submodule `D` that meets `N` trivially is added to all its members. -/
theorem reflTransGen_isFiltrationStep_sup_of_disjoint {D N P Q : Submodule A V}
    (hD : Disjoint D N) (hQ : Q ≤ N)
    (h : Relation.ReflTransGen (IsFiltrationStep W) P Q) :
    Relation.ReflTransGen (IsFiltrationStep W) (D ⊔ P) (D ⊔ Q) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.tail (ih (hstep.1.trans hQ))
      (hstep.sup_of_disjoint (hD.mono_right hQ))

/-- Moving a submodule to the bottom of a filtration.  Let `D` be a submodule such that, for
every filtration step `N ≤ N'` with `D ≤ N'` and `D` not contained in `N`, the submodule `N'`
is the direct sum of `D` and `N`; let `R` be a statement that holds whenever there is such a
step.  If the zero submodule is joined to `Q ≥ D` by filtration steps, then so is `D`, and `R`
holds unless `D` is zero. -/
theorem reflTransGen_isFiltrationStep_peel (D : Submodule A V) (R : Prop)
    (H : ∀ N N' : Submodule A V, IsFiltrationStep W N N' → D ≤ N' → ¬ D ≤ N →
      Disjoint D N ∧ D ⊔ N = N' ∧ R)
    {Q : Submodule A V} (h : Relation.ReflTransGen (IsFiltrationStep W) ⊥ Q) (hD : D ≤ Q) :
    Relation.ReflTransGen (IsFiltrationStep W) D Q ∧ (D ≠ ⊥ → R) := by
  induction h with
  | refl =>
    obtain rfl : D = ⊥ := le_bot_iff.1 hD
    exact ⟨Relation.ReflTransGen.refl, fun h => (h rfl).elim⟩
  | tail hM hstep ih =>
    rename_i M M'
    by_cases hDM : D ≤ M
    · exact ⟨(ih hDM).1.tail hstep, (ih hDM).2⟩
    · obtain ⟨hdis, hsup, hR⟩ := H M M' hstep hD hDM
      have h1 := reflTransGen_isFiltrationStep_sup_of_disjoint hdis le_rfl hM
      rw [sup_bot_eq, hsup] at h1
      exact ⟨h1, fun _ => hR⟩

/-- A chain of filtration steps from a submodule `D` to the whole module gives a filtration of
the quotient by `D`. -/
theorem hasFiltration_quotient_of_reflTransGen {D : Submodule A V}
    (h : Relation.ReflTransGen (IsFiltrationStep W) D ⊤) : HasFiltration A W (V ⧸ D) := by
  rw [hasFiltration_iff_reflTransGen]
  have key : ∀ Q : Submodule A V, Relation.ReflTransGen (IsFiltrationStep W) D Q →
      D ≤ Q ∧ Relation.ReflTransGen (IsFiltrationStep W) (⊥ : Submodule A (V ⧸ D))
        (Q.map D.mkQ) := by
    intro Q hQ
    induction hQ with
    | refl =>
      refine ⟨le_rfl, ?_⟩
      rw [Submodule.mkQ_map_self]
    | tail _ hstep ih =>
      refine ⟨ih.1.trans hstep.1, ih.2.tail (hstep.map_of_ker_le ?_)⟩
      rw [Submodule.ker_mkQ]
      exact ih.1
  have := (key ⊤ h).2
  rwa [Submodule.map_top, Submodule.range_mkQ] at this

end Tilting
