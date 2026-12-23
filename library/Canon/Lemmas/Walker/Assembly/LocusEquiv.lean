/-
Irreducible loci of isomorphic groups and their orientations.
-/
import Canon.Casson.Heegaard
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.SU2Rep.LocusMap
import Canon.Lemmas.SU2Rep.StandardGenerators
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Irreducible loci of isomorphic groups

An isomorphism of groups induces a diffeomorphism of the irreducible loci of their representation
spaces.  It carries the orientation that a presentation induces to the one that the image of the
presentation induces, and likewise for the symplectic orientation of a surface group.

## Main results

* `ComparisonTheorems.Walker.exists_locus_diffeomorph`
* `ComparisonTheorems.Walker.isPresentationOrientation_of_preserves`
* `ComparisonTheorems.Walker.isSymplecticOrientation_of_preserves`
-/

open Matrix SU2Rep
open Casson.IsCassonOrientation
open scoped Manifold ContDiff

namespace ComparisonTheorems.Walker

variable {Γ Γ' : Type*} [Group Γ] [Group Γ'] {n : ℕ}

section Diffeomorphism

variable [HasTraceCharts Γ n] [HasTraceCharts Γ' n]

omit [HasTraceCharts Γ n] [HasTraceCharts Γ' n] in
/-- Restriction along an isomorphism is undone by restriction along its inverse. -/
theorem leftInverse_of_isRestriction (e : Γ ≃* Γ') {r : irreducibleLocus Γ' → irreducibleLocus Γ}
    {s : irreducibleLocus Γ → irreducibleLocus Γ'}
    (hr : ∀ x, RepSpace.IsRestriction (e : Γ →* Γ') x.1 (r x).1)
    (hs : ∀ x, RepSpace.IsRestriction (e.symm : Γ' →* Γ) x.1 (s x).1) :
    Function.LeftInverse s r := by
  rintro ⟨_, ρ, rfl, hρ⟩
  have h := hs (r ⟨RepSpace.mk ρ, ρ, rfl, hρ⟩)
  rw [eq_mk_of_isRestriction (hr ⟨RepSpace.mk ρ, ρ, rfl, hρ⟩)] at h
  refine Subtype.ext ((eq_mk_of_isRestriction h).trans (congrArg RepSpace.mk ?_))
  ext1 γ
  exact congrArg ρ (e.apply_symm_apply γ)

/-- An isomorphism of groups induces a diffeomorphism of irreducible loci, the restriction along the
isomorphism. -/
theorem exists_locus_diffeomorph (e : Γ ≃* Γ') :
    ∃ h : irreducibleLocus Γ' ≃ₘ⟮𝓡 n, 𝓡 n⟯ irreducibleLocus Γ,
      ∀ x, RepSpace.IsRestriction (e : Γ →* Γ') x.1 (h x).1 := by
  obtain ⟨r, hr⟩ := exists_isRestriction_of_surjective (φ := (e : Γ →* Γ')) e.surjective
  obtain ⟨s, hs⟩ := exists_isRestriction_of_surjective (φ := (e.symm : Γ' →* Γ)) e.symm.surjective
  exact ⟨⟨⟨r, s, leftInverse_of_isRestriction e hr hs, leftInverse_of_isRestriction e.symm hs hr⟩,
    contMDiff_of_isRestriction hr, contMDiff_of_isRestriction hs⟩, hr⟩

/-- The restriction along an isomorphism carries trace coordinates to trace coordinates, so it
preserves orientation in the first of them when it does in the second. -/
theorem preservesAt_traceCoord_of_isRestriction {e : Γ ≃* Γ'}
    {h : irreducibleLocus Γ' ≃ₘ⟮𝓡 n, 𝓡 n⟯ irreducibleLocus Γ}
    (hh : ∀ x, RepSpace.IsRestriction (e : Γ →* Γ') x.1 (h x).1)
    {o : Manifold.Orientation (𝓡 n) (irreducibleLocus Γ)}
    {o' : Manifold.Orientation (𝓡 n) (irreducibleLocus Γ')} (ho : o'.Preserves o h)
    {γ : Fin n → Γ} {x : irreducibleLocus Γ'}
    (hγ : o.PreservesAt (Manifold.Orientation.euclidean n) (traceCoord γ) (h x)) :
    o'.PreservesAt (Manifold.Orientation.euclidean n) (traceCoord (e ∘ γ)) x := by
  have e₁ := traceCoord_of_isRestriction hh γ
  rw [show (traceCoord (e ∘ γ) : irreducibleLocus Γ' → _) = traceCoord γ ∘ h from e₁.symm]
  exact hγ.comp (ho x) ((contMDiff_traceCoord_locus (n := n) _).mdifferentiableAt (by simp))
    (h.contMDiff.mdifferentiable (by simp) x)

/-- Let `P` and `P'` say which trace functions are positively oriented coordinates at a
representation of `Γ` and of `Γ'`.  When an isomorphism `e` carries `P` to `P'`, and an orientation
is described by `P`, then the orientation that the restriction along `e` carries to it is described
by `P'`. -/
theorem preservesAt_of_frames {e : Γ ≃* Γ'}
    {h : irreducibleLocus Γ' ≃ₘ⟮𝓡 n, 𝓡 n⟯ irreducibleLocus Γ}
    (hh : ∀ x, RepSpace.IsRestriction (e : Γ →* Γ') x.1 (h x).1)
    {o : Manifold.Orientation (𝓡 n) (irreducibleLocus Γ)}
    {o' : Manifold.Orientation (𝓡 n) (irreducibleLocus Γ')} (ho : o'.Preserves o h)
    {P : (Γ →* specialUnitaryGroup (Fin 2) ℂ) → (Fin n → Γ) → Prop}
    {P' : (Γ' →* specialUnitaryGroup (Fin 2) ℂ) → (Fin n → Γ') → Prop}
    (h₁ : ∀ ρ γ, P (ρ.comp e) γ → P' ρ (e ∘ γ))
    (h₂ : ∀ ρ γ, P' ρ γ → P (ρ.comp e) (e.symm ∘ γ))
    (H : ∀ ρ (hρ : RepSpace.mk ρ ∈ irreducibleLocus Γ), (∃ γ, P ρ γ) ∧ ∀ γ, P ρ γ →
      o.PreservesAt (Manifold.Orientation.euclidean n) (traceCoord γ) ⟨RepSpace.mk ρ, hρ⟩)
    (ρ : Γ' →* specialUnitaryGroup (Fin 2) ℂ) (hρ : RepSpace.mk ρ ∈ irreducibleLocus Γ') :
    (∃ γ, P' ρ γ) ∧ ∀ γ, P' ρ γ →
      o'.PreservesAt (Manifold.Orientation.euclidean n) (traceCoord γ) ⟨RepSpace.mk ρ, hρ⟩ := by
  have hσ := eq_mk_of_isRestriction (hh ⟨RepSpace.mk ρ, hρ⟩)
  have hσ' : RepSpace.mk (ρ.comp (e : Γ →* Γ')) ∈ irreducibleLocus Γ := hσ ▸ (h _).2
  obtain ⟨⟨γ, hγ⟩, H⟩ := H _ hσ'
  refine ⟨⟨e ∘ γ, h₁ ρ γ hγ⟩, fun γ' hγ' => ?_⟩
  have h1 := H _ (h₂ ρ γ' hγ')
  rw [show (⟨_, hσ'⟩ : irreducibleLocus Γ) = h ⟨_, hρ⟩ from Subtype.ext hσ.symm] at h1
  have h2 := preservesAt_traceCoord_of_isRestriction hh ho h1
  rwa [show e ∘ e.symm ∘ γ' = γ' from funext fun i => e.apply_symm_apply _] at h2

end Diffeomorphism

/-- A crossed homomorphism read through an isomorphism of groups. -/
theorem comp_symm_mem_cocycles (e : Γ ≃* Γ') {σ : Γ →* specialUnitaryGroup (Fin 2) ℂ}
    {ρ : Γ' →* specialUnitaryGroup (Fin 2) ℂ} (hσ : ∀ x, σ x = ρ (e x))
    {f : Γ → Matrix (Fin 2) (Fin 2) ℂ} (hf : f ∈ cocycles σ) : f ∘ e.symm ∈ cocycles ρ := by
  have h := comp_mem_cocycles_restrict hf (e.symm : Γ' →* Γ)
  rwa [show σ.comp (e.symm : Γ' →* Γ) = ρ from MonoidHom.ext fun x =>
    (hσ _).trans (congrArg ρ (e.apply_symm_apply x))] at h

/-- The frame of a presentation read through an isomorphism of groups. -/
theorem presentationFrame_apply_mulEquiv {F F' : Type*} [Group F] [Group F'] {k : ℕ}
    (eF : F ≃* F') {σ : F →* specialUnitaryGroup (Fin 2) ℂ}
    {σ' : F' →* specialUnitaryGroup (Fin 2) ℂ} (hσ : ∀ x, σ x = σ' (eF x))
    {f : Fin n → F → Matrix (Fin 2) (Fin 2) ℂ} {f' : Fin n → F' → Matrix (Fin 2) (Fin 2) ℂ}
    (hf : ∀ j x, f j x = f' j (eF x)) (ν : Fin k → Fin 3 → F → Matrix (Fin 2) (Fin 2) ℂ)
    (q : Fin (3 + (n + k * 3))) (x : F) :
    presentationFrame σ' f' (fun i a => ν i a ∘ eF.symm) q (eF x) =
      presentationFrame σ f ν q x := by
  unfold presentationFrame
  refine Fin.addCases (fun i => ?_) (fun j => ?_) q
  · rw [Fin.append_left, Fin.append_left]
    simp [orbitCocycle, hσ]
  · rw [Fin.append_right, Fin.append_right]
    refine Fin.addCases (fun i => ?_) (fun j => ?_) j
    · rw [Fin.append_left, Fin.append_left, hf]
    · rw [Fin.append_right, Fin.append_right]
      exact congrArg _ (eF.symm_apply_apply x)

/-- Trace functions that are positively oriented for a presentation are so for its image under
isomorphisms. -/
theorem isPositiveTraceFrame_of_mulEquiv {F F' : Type*} [Group F] [Group F'] {m k : ℕ}
    (eF : F ≃* F') (e : Γ ≃* Γ') {c : Fin m → F} {r : Fin k → F} {p : F →* Γ} {p' : F' →* Γ'}
    (hp : ∀ x, p' (eF x) = e (p x)) {ρ : Γ' →* specialUnitaryGroup (Fin 2) ℂ} {γ : Fin n → Γ}
    (h : IsPositiveTraceFrame c r p (ρ.comp e) γ) :
    IsPositiveTraceFrame (eF ∘ c) (eF ∘ r) p' ρ (e ∘ γ) := by
  obtain ⟨hn, f, ν, hf, hν, hνr, hdet, hdet'⟩ := h
  refine ⟨hn, fun j => f j ∘ e.symm, fun i a => ν i a ∘ eF.symm,
    fun j => comp_symm_mem_cocycles e (fun _ => rfl) (hf j),
    fun i a => comp_symm_mem_cocycles eF (fun x => congrArg ρ (hp x).symm) (hν i a),
    fun i a i' => (congrArg (ν i a) (eF.symm_apply_apply _)).trans (hνr i a i'), ?_, ?_⟩
  · refine hdet.trans_eq (congrArg Matrix.det (Matrix.ext fun q s => ?_))
    refine congrArg (fun X => su2Coord X (finProdFinEquiv.symm s).2) (Eq.symm ?_)
    exact presentationFrame_apply_mulEquiv eF (fun x => congrArg ρ (hp x).symm)
      (fun j x => congrArg (f j) (by simp [hp])) ν _ _
  · refine hdet'.trans_eq (congrArg Matrix.det (Matrix.ext fun i j => ?_))
    simp [traceDeriv]

variable [HasTraceCharts Γ n] [HasTraceCharts Γ' n]

/-- **The orientation induced by a presentation** is carried by an isomorphism to the one that the
image of the presentation induces. -/
theorem isPresentationOrientation_of_preserves {F F' : Type*} [Group F] [Group F'] {m k : ℕ}
    (eF : F ≃* F') {e : Γ ≃* Γ'} {c : FreeGroupBasis (Fin m) F} {c' : FreeGroupBasis (Fin m) F'}
    (hc : ∀ i, c' i = eF (c i)) {r : Fin k → F} {p : F →* Γ} {p' : F' →* Γ'}
    (hp : ∀ x, p' (eF x) = e (p x)) {h : irreducibleLocus Γ' ≃ₘ⟮𝓡 n, 𝓡 n⟯ irreducibleLocus Γ}
    (hh : ∀ x, RepSpace.IsRestriction (e : Γ →* Γ') x.1 (h x).1)
    {o : Manifold.Orientation (𝓡 n) (irreducibleLocus Γ)}
    {o' : Manifold.Orientation (𝓡 n) (irreducibleLocus Γ')} (ho : o'.Preserves o h)
    (H : IsPresentationOrientation c r p o) : IsPresentationOrientation c' (eF ∘ r) p' o' := by
  obtain ⟨hsurj, hker, H⟩ := H
  have hp' : ∀ y, p' y = e (p (eF.symm y)) := fun y => by rw [← hp, eF.apply_symm_apply]
  refine ⟨fun y => ?_, ?_, fun ρ hρ => ?_⟩
  · obtain ⟨x, hx⟩ := hsurj (e.symm y)
    exact ⟨eF x, by rw [hp, hx, e.apply_symm_apply]⟩
  · have hmap := Subgroup.map_normalClosure (Set.range r) eF.toMonoidHom eF.surjective
    rw [← hker] at hmap
    rw [Set.range_comp]
    refine Eq.trans ?_ hmap
    ext y
    rw [Subgroup.mem_map_equiv, MonoidHom.mem_ker, MonoidHom.mem_ker, hp',
      MulEquiv.map_eq_one_iff]
  · have hcc : ⇑c' = eF ∘ c := funext hc
    rw [hcc]
    refine preservesAt_of_frames hh ho (fun ρ γ => isPositiveTraceFrame_of_mulEquiv eF e hp)
      (fun ρ γ hγ => ?_) H ρ hρ
    have h2 := isPositiveTraceFrame_of_mulEquiv eF.symm e.symm (p' := p)
      (ρ := ρ.comp (e : Γ →* Γ')) (γ := γ) (fun y => by rw [hp', e.symm_apply_apply])
      (by convert hγ using 1; ext1 y; exact congrArg ρ (e.apply_symm_apply y))
    rwa [show eF.symm ∘ c' = c from funext fun i => by simp [hc],
      show eF.symm ∘ eF ∘ r = r from funext fun i => eF.symm_apply_apply _] at h2

omit [HasTraceCharts Γ n] [HasTraceCharts Γ' n] in
/-- Trace functions that are positively oriented for the symplectic form are so for its image under
an isomorphism. -/
theorem isPositiveSymplecticFrame_of_mulEquiv {g : ℕ} (e : Γ ≃* Γ') {a b : Fin g → Γ}
    {a' b' : Fin g → Γ'} (hab : IsStandardGenerators a b) (hab' : IsStandardGenerators a' b')
    (ha : ∀ i, a' i = e (a i)) (hb : ∀ i, b' i = e (b i))
    {ρ : Γ' →* specialUnitaryGroup (Fin 2) ℂ} {γ : Fin n → Γ}
    (h : IsPositiveSymplecticFrame hab (ρ.comp e) γ) :
    IsPositiveSymplecticFrame hab' ρ (e ∘ γ) := by
  obtain ⟨f, hf, hdet⟩ := h
  refine ⟨fun j => ⟨f j ∘ e.symm, comp_symm_mem_cocycles e (fun _ => rfl) (f j).2⟩, ?_, ?_⟩
  · rw [← hf]
    ext i j
    simp only [Matrix.of_apply, goldmanPairing]
    rw [show a' = fun i => (e : Γ →* Γ') (a i) from funext ha,
      show b' = fun i => (e : Γ →* Γ') (b i) from funext hb, goldmanForm_map]
    simp
  · refine hdet.trans_eq (congrArg Matrix.det (Matrix.ext fun i j => ?_))
    simp [traceDeriv]

/-- **The symplectic orientation** is carried by an isomorphism of surface groups to the one formed
with the images of the standard generators. -/
theorem isSymplecticOrientation_of_preserves {g : ℕ} {e : Γ ≃* Γ'} {a b : Fin g → Γ}
    {a' b' : Fin g → Γ'} (ha : ∀ i, a' i = e (a i)) (hb : ∀ i, b' i = e (b i))
    {h : irreducibleLocus Γ' ≃ₘ⟮𝓡 n, 𝓡 n⟯ irreducibleLocus Γ}
    (hh : ∀ x, RepSpace.IsRestriction (e : Γ →* Γ') x.1 (h x).1)
    {o : Manifold.Orientation (𝓡 n) (irreducibleLocus Γ)}
    {o' : Manifold.Orientation (𝓡 n) (irreducibleLocus Γ')} (ho : o'.Preserves o h)
    (H : IsSymplecticOrientation a b o) : IsSymplecticOrientation a' b' o' := by
  obtain ⟨hab, H⟩ := H
  have hab' : IsStandardGenerators a' b' := by
    have := hab.map_mulEquiv e
    rwa [← funext ha, ← funext hb] at this
  refine ⟨hab', preservesAt_of_frames hh ho
    (fun ρ γ => isPositiveSymplecticFrame_of_mulEquiv e hab hab' ha hb) (fun ρ γ hγ => ?_) H⟩
  refine isPositiveSymplecticFrame_of_mulEquiv e.symm hab' hab (fun i => by simp [ha])
    (fun i => by simp [hb]) ?_
  convert hγ using 1
  ext1 y
  exact congrArg ρ (e.apply_symm_apply y)

end ComparisonTheorems.Walker
