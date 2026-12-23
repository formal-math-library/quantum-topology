import Canon.Lemmas.MainEquivalence.Parabolic.RegularTwist

/-!
# Modifications induced from the Levi quotient

Let `P → M` be a map of affine groups with a section. A torsor under `P` with a reduction to `M`
over `S` can be modified through its torsor under `M`: a torsor `V'` under `M` that becomes the same
over `K` gives a torsor under `P`, once a reduction over `S` is chosen. Such modifications are said
to be induced; every `V'` gives one, and maps of the torsors under `M` extend uniquely to the
induced modifications as soon as their positions are bounded.

## Main results

* `MainEquivalence.IsInducedModification`: the modifications induced from the Levi quotient.
* `MainEquivalence.exists_isInducedModification`: existence.
* `MainEquivalence.IsInducedModification.existsUnique_hom`: maps between induced modifications.
-/

noncomputable section

universe u

open HopfAlgebra LanglandsSpectral TensorProduct

namespace MainEquivalence

variable {k H L S K S₁ K₁ : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing L]
  [HopfAlgebra k L] [CommRing S] [Algebra k S] [CommRing K] [Algebra k K] [CommRing S₁]
  [Algebra k S₁] [CommRing K₁] [Algebra k K₁] {i : H →ₐc[k] L} {r : L →ₐc[k] H}
  {χ : S →ₐ[k] K} {χ₁ : S₁ →ₐ[k] K₁} {f : S →ₐ[k] S₁} {f' : K →ₐ[k] K₁}

/-- The torsors `E` and `E'` under `P` come from the torsors `V` and `V'` under `M` in the same way
over the larger base. -/
def IsInducedModification (i : H →ₐc[k] L) {E E' : AffineTorsor k H S} {V V' : AffineTorsor k L S}
    {F : AffineTorsor k H K} {W : AffineTorsor k L K} (p : HomAlong r (AlgHom.id k S) V E)
    (φ : AffineTorsor.Hom χ E F) (ψ : AffineTorsor.Hom χ V W) (φ' : AffineTorsor.Hom χ E' F)
    (ψ' : AffineTorsor.Hom χ V' W) : Prop :=
  ∃ (σ : HomAlong i (AlgHom.id k S) E V) (σ' : HomAlong i (AlgHom.id k S) E' V'),
    σ.toAlgHom.comp p.toAlgHom = AlgHom.id k V.A ∧ σ'.map φ' ψ' = σ.map φ ψ

/-- The torsor `V'` may be replaced by an isomorphic one. -/
theorem IsInducedModification.of_hom {E E' : AffineTorsor k H S} {V V' V₁ : AffineTorsor k L S}
    {F : AffineTorsor k H K} {W : AffineTorsor k L K} {p : HomAlong r (AlgHom.id k S) V E}
    {φ : AffineTorsor.Hom χ E F} {ψ : AffineTorsor.Hom χ V W} {φ' : AffineTorsor.Hom χ E' F}
    {ψ' : AffineTorsor.Hom χ V' W} (h : IsInducedModification i p φ ψ φ' ψ')
    {ψ₁ : AffineTorsor.Hom χ V₁ W} (a : AffineTorsor.Hom (AlgHom.id k S) V' V₁)
    (ha : ψ₁.toAlgHom.comp a.toAlgHom = ψ'.toAlgHom) : IsInducedModification i p φ ψ φ' ψ₁ := by
  obtain ⟨σ, σ', hσ, h⟩ := h
  refine ⟨σ, σ'.homComp a fun _ ↦ rfl, hσ, HomAlong.map_eq ?_⟩
  rw [← h, HomAlong.map_comp, ← ha]
  rfl

variable [Algebra.FinitePresentation k H] [Algebra.FinitePresentation k L]
  {E : AffineTorsor k H S} {V V' : AffineTorsor k L S} {F : AffineTorsor k H K}
  {W : AffineTorsor k L K} {p : HomAlong r (AlgHom.id k S) V E} {φ : AffineTorsor.Hom χ E F}
  {ψ : AffineTorsor.Hom χ V W} {ψ' : AffineTorsor.Hom χ V' W}

/-- **Every modification of the torsor under `M` induces one of the torsor under `P`**, if the
latter has a reduction. -/
theorem exists_isInducedModification (hir : ∀ x, i (r x) = x)
    (h : ∃ σ : HomAlong i (AlgHom.id k S) E V, σ.toAlgHom.comp p.toAlgHom = AlgHom.id k V.A)
    {q : HomAlong r (AlgHom.id k K) W F}
    (hq : q.toAlgHom.comp ψ.toAlgHom = φ.toAlgHom.comp p.toAlgHom) :
    ∃ (E' : AffineTorsor k H S) (p' : HomAlong r (AlgHom.id k S) V' E')
      (φ' : AffineTorsor.Hom χ E' F), φ'.toAlgHom.comp p'.toAlgHom = q.toAlgHom.comp ψ'.toAlgHom ∧
        IsInducedModification i p φ ψ φ' ψ' := by
  obtain ⟨σ, hσ⟩ := h
  obtain ⟨E', ⟨σ'⟩⟩ := exists_homAlong i V'
  obtain ⟨φ', hφ', -⟩ := σ'.existsUnique_hom (σ.map φ ψ) ψ'
  obtain ⟨p', hp'⟩ := σ'.exists_comp_eq_id hir
  refine ⟨E', p', φ', ?_, σ, σ', hσ, HomAlong.map_eq hφ'⟩
  have h1 : (σ.map φ ψ).toAlgHom.comp q.toAlgHom = AlgHom.id k W.A := by
    refine algHom_ext_of_hom ψ (fun b ↦ ?_) ?_
    · simp [HomAlong.map_algebraMap]
    · rw [AlgHom.comp_assoc, hq, ← AlgHom.comp_assoc, HomAlong.map_comp, AlgHom.comp_assoc, hσ]
      rfl
  refine (σ.map φ ψ).toAlgHom_eq_of_comp_eq (p := p'.homComp φ' (χ := χ) fun _ ↦ rfl)
    (q := q.compHom ψ' (χ := χ) fun _ ↦ rfl) ?_
  change (σ.map φ ψ).toAlgHom.comp (φ'.toAlgHom.comp p'.toAlgHom) =
    (σ.map φ ψ).toAlgHom.comp (q.toAlgHom.comp ψ'.toAlgHom)
  rw [← AlgHom.comp_assoc, hφ', AlgHom.comp_assoc, hp', ← AlgHom.comp_assoc, h1]
  rfl

/-- **Maps of torsors carry induced modifications along**, as soon as the twisted points over the
second base are regular on the modification. -/
theorem IsInducedModification.existsUnique_hom {E' : AffineTorsor k H S}
    {φ' : AffineTorsor.Hom χ E' F} (h : IsInducedModification i p φ ψ φ' ψ')
    {E₁ E₁' : AffineTorsor k H S₁} {V₁ V₁' : AffineTorsor k L S₁} {F₁ : AffineTorsor k H K₁}
    {W₁ : AffineTorsor k L K₁} {p₁ : HomAlong r (AlgHom.id k S₁) V₁ E₁}
    {φ₁ : AffineTorsor.Hom χ₁ E₁ F₁} {ψ₁ : AffineTorsor.Hom χ₁ V₁ W₁}
    {φ₁' : AffineTorsor.Hom χ₁ E₁' F₁} {ψ₁' : AffineTorsor.Hom χ₁ V₁' W₁}
    (h₁ : IsInducedModification i p₁ φ₁ ψ₁ φ₁' ψ₁')
    (hreg : ∀ g : twistedPoints i r V₁, ∃ g' : twistedPoints i r V₁',
      mapTwisted ψ₁' g' = mapTwisted ψ₁ g)
    (hinj : Function.Injective φ₁'.toAlgHom)
    {a : AffineTorsor.Hom f E E₁} {b : AffineTorsor.Hom f V V₁} {b' : AffineTorsor.Hom f V' V₁'}
    {c : AffineTorsor.Hom f' F F₁} {d : AffineTorsor.Hom f' W W₁}
    (hp : p₁.toAlgHom.comp b.toAlgHom = a.toAlgHom.comp p.toAlgHom)
    (hc : c.toAlgHom.comp φ.toAlgHom = φ₁.toAlgHom.comp a.toAlgHom)
    (hd : d.toAlgHom.comp ψ.toAlgHom = ψ₁.toAlgHom.comp b.toAlgHom)
    (hd' : d.toAlgHom.comp ψ'.toAlgHom = ψ₁'.toAlgHom.comp b'.toAlgHom) :
    ∃! a' : AffineTorsor.Hom f E' E₁',
      φ₁'.toAlgHom.comp a'.toAlgHom = c.toAlgHom.comp φ'.toAlgHom := by
  obtain ⟨σ, σ', hσ, hσ'⟩ := h
  obtain ⟨τ, τ', hτ, hτ'⟩ := h₁
  have h1 : (σ.map a b).toAlgHom.comp p₁.toAlgHom = AlgHom.id k V₁.A := by
    refine algHom_ext_of_hom b (fun x ↦ ?_) ?_
    · simp [HomAlong.map_algebraMap]
    · rw [AlgHom.comp_assoc, hp, ← AlgHom.comp_assoc, HomAlong.map_comp, AlgHom.comp_assoc, hσ]
      rfl
  obtain ⟨g, hg, -⟩ := p₁.existsUnique_move_eq hτ h1
  obtain ⟨g', hg'⟩ := hreg g
  have h2 : (τ'.move g').map φ₁' ψ₁' = (σ.map a b).map φ₁ ψ₁ := by
    rw [HomAlong.map_move, hτ', hg', ← HomAlong.map_move, hg]
  obtain ⟨a', ha', -⟩ := σ'.existsUnique_hom (τ'.move g') b'
  have h3 : φ₁'.toAlgHom.comp a'.toAlgHom = c.toAlgHom.comp φ'.toAlgHom := by
    refine ((σ.map a b).map φ₁ ψ₁).toAlgHom_eq_of_comp_eq
      (p := homAlongId (φ₁'.comp a' (χ := χ₁.comp f) fun _ ↦ rfl))
      (q := homAlongId (c.comp φ' (χ := f'.comp χ) fun _ ↦ rfl)) ?_
    change ((σ.map a b).map φ₁ ψ₁).toAlgHom.comp (φ₁'.toAlgHom.comp a'.toAlgHom) =
      ((σ.map a b).map φ₁ ψ₁).toAlgHom.comp (c.toAlgHom.comp φ'.toAlgHom)
    have h4 : (σ.map φ ψ).map c d = (σ.map a b).map φ₁ ψ₁ := HomAlong.map_map hc hd
    have h5 : ((σ.map a b).map φ₁ ψ₁).toAlgHom.comp φ₁'.toAlgHom =
        ψ₁'.toAlgHom.comp (τ'.move g').toAlgHom := by
      rw [← h2, HomAlong.map_comp]
    have h6 : (σ.map φ ψ).toAlgHom.comp φ'.toAlgHom = ψ'.toAlgHom.comp σ'.toAlgHom := by
      rw [← hσ', HomAlong.map_comp]
    rw [← AlgHom.comp_assoc, h5, AlgHom.comp_assoc, ha', ← AlgHom.comp_assoc, ← hd', ← h4,
      AlgHom.comp_assoc, ← h6, ← AlgHom.comp_assoc, ← AlgHom.comp_assoc, HomAlong.map_comp]
  refine ⟨a', h3, fun a'' h ↦ AffineTorsor.Hom.ext (AlgHom.ext fun x ↦ hinj ?_)⟩
  exact DFunLike.congr_fun (h.trans h3.symm) x

end MainEquivalence
