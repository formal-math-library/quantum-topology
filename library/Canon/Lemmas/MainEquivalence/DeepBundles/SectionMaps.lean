import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.Shear
import Canon.Lemmas.MainEquivalence.DeepBundles.InducedTorsor
import Canon.Lemmas.MainEquivalence.DeepBundles.TwistedPoints

/-!
# Maps of torsors with sections

Let `P → M` be a retraction of affine groups, `E` a torsor under `P` and `V` a torsor under `M`.
The maps `V → E` along the inclusion of `M` exhibit `E` as induced from `V`. They are carried along
by pairs of maps of torsors, together with the twisted points of `V` that move them.

## Main definitions

* `LanglandsSpectral.HomAlong.map`: the image of a map `V → E` under maps of torsors.

## Main results

* `LanglandsSpectral.HomAlong.toAlgHom_eq_of_comp_eq`: maps into an induced torsor are determined by
  their restrictions.
* `LanglandsSpectral.HomAlong.map_move`: moved maps have moved images.
-/

noncomputable section

universe u

open WithConv TensorProduct HopfAlgebra

namespace LanglandsSpectral

variable {k H L : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing L] [HopfAlgebra k L]
  {i : H →ₐc[k] L} {r : L →ₐc[k] H} {A A' A'' : Type u} [CommRing A] [Algebra k A] [CommRing A']
  [Algebra k A'] [CommRing A''] [Algebra k A''] {ψ : A →ₐ[k] A'} {E : AffineTorsor k H A}
  {V : AffineTorsor k L A} {E' : AffineTorsor k H A'} {V' : AffineTorsor k L A'}

/-- A map of torsors as a map along the identity of the group. -/
def homAlongId (f : AffineTorsor.Hom ψ E E') : HomAlong (BialgHom.id k H) ψ E E' where
  toAlgHom := f.toAlgHom
  coact_apply a := (f.isEquivariant.apply a).symm
  map_algebraMap := f.map_algebraMap

namespace HomAlong

/-- Maps into an induced torsor are determined by their composites with the reduction. -/
theorem toAlgHom_eq_of_comp_eq (σ : HomAlong i (AlgHom.id k A) E V) {K B : Type u} [CommRing K]
    [HopfAlgebra k K] [CommRing B] [Algebra k B] {T : AffineTorsor k K B} {π : K →ₐc[k] H}
    {χ χ' : B →ₐ[k] A} {p : HomAlong π χ T E} {q : HomAlong π χ' T E}
    (h : σ.toAlgHom.comp p.toAlgHom = σ.toAlgHom.comp q.toAlgHom) : p.toAlgHom = q.toAlgHom := by
  have key {χ : B →ₐ[k] A} (f : HomAlong π χ T E) (a : T.A) : σ.shearHom (f.toAlgHom a) =
      Algebra.TensorProduct.map (σ.toAlgHom.comp f.toAlgHom) (π : K →ₐ[k] H)
        (T.coaction.coact a) := by
    rw [shearHom_apply, f.coact_apply]
    induction T.coaction.coact a using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul x c => simp
  exact AlgHom.ext fun a ↦ σ.injective_shearHom (by rw [key, key, h])

/-- The image of a section under maps of torsors. -/
def map (σ : HomAlong i (AlgHom.id k A) E V) (a : AffineTorsor.Hom ψ E E')
    (b : AffineTorsor.Hom ψ V V') : HomAlong i (AlgHom.id k A') E' V' :=
  (existsUnique_extend a (χ := AlgHom.id k A') (χ' := ψ) (fun _ ↦ rfl)
    (σ.homComp b fun _ ↦ rfl)).exists.choose

variable {σ : HomAlong i (AlgHom.id k A) E V} {a : AffineTorsor.Hom ψ E E'}
  {b : AffineTorsor.Hom ψ V V'}

variable (σ a b) in
/-- The image of a section commutes with the maps of torsors. -/
theorem map_comp : (σ.map a b).toAlgHom.comp a.toAlgHom = b.toAlgHom.comp σ.toAlgHom :=
  (existsUnique_extend a (χ := AlgHom.id k A') (χ' := ψ) (fun _ ↦ rfl)
    (σ.homComp b fun _ ↦ rfl)).exists.choose_spec

/-- It is the only section that does. -/
theorem map_eq {τ : HomAlong i (AlgHom.id k A') E' V'}
    (h : τ.toAlgHom.comp a.toAlgHom = b.toAlgHom.comp σ.toAlgHom) : σ.map a b = τ :=
  HomAlong.ext (algHom_ext_of_hom a
    (fun x ↦ ((σ.map a b).map_algebraMap x).trans (τ.map_algebraMap x).symm)
    ((σ.map_comp a b).trans h.symm))

/-- Images under composites. -/
theorem map_map {B : Type u} [CommRing B] [Algebra k B] {ψ' : A' →ₐ[k] A''} {χ : A →ₐ[k] B}
    {χ' : B →ₐ[k] A''} {E'' : AffineTorsor k H A''} {V'' : AffineTorsor k L A''}
    {D : AffineTorsor k H B} {W : AffineTorsor k L B} {a' : AffineTorsor.Hom ψ' E' E''}
    {b' : AffineTorsor.Hom ψ' V' V''} {c : AffineTorsor.Hom χ E D} {c' : AffineTorsor.Hom χ' D E''}
    {d : AffineTorsor.Hom χ V W} {d' : AffineTorsor.Hom χ' W V''}
    (h : a'.toAlgHom.comp a.toAlgHom = c'.toAlgHom.comp c.toAlgHom)
    (h' : b'.toAlgHom.comp b.toAlgHom = d'.toAlgHom.comp d.toAlgHom) :
    (σ.map a b).map a' b' = (σ.map c d).map c' d' := by
  refine map_eq (algHom_ext_of_hom a (fun x ↦ ?_) ?_)
  · simp [a'.map_algebraMap, b'.map_algebraMap, HomAlong.map_algebraMap]
  · rw [AlgHom.comp_assoc, h, ← AlgHom.comp_assoc, map_comp, AlgHom.comp_assoc, map_comp,
      ← AlgHom.comp_assoc, ← h', AlgHom.comp_assoc, AlgHom.comp_assoc, map_comp]

/-- **Moved sections have moved images.** -/
theorem map_move (g : twistedPoints i r V) :
    (σ.move g).map a b = (σ.map a b).move (mapTwisted b g) := by
  refine map_eq ?_
  have e : (E'.act (σ.map a b).toAlgHom (mapTwisted b g)).comp a.toAlgHom =
      E.act ((σ.map a b).toAlgHom.comp a.toAlgHom) (mapTwisted b g) :=
    E.isAlgebraCoaction.act_comp_of_isEquivariant E'.isAlgebraCoaction a.isEquivariant _ _
  rw [move_toAlgHom, e, map_comp, coe_mapTwisted, move_toAlgHom, E.comp_act]

/-- A section moved twice. -/
theorem move_mul (g g' : twistedPoints i r V) : σ.move (g * g') = (σ.move g).move g' :=
  HomAlong.ext (E.act_mul _ _ _)

variable (κ : HomAlong r ψ V E') (φ : AffineTorsor.Hom ψ V V')

/-- A map along the retraction factors through a map over one base, and its sections are those of
that map. -/
theorem exists_comp_iff : ∃ h : HomAlong r (AlgHom.id k A') V' E',
    ∀ σ : HomAlong i (AlgHom.id k A') E' V',
      σ.toAlgHom.comp κ.toAlgHom = φ.toAlgHom ↔ σ.toAlgHom.comp h.toAlgHom = AlgHom.id k V'.A := by
  obtain ⟨h, hh, -⟩ := existsUnique_extend φ (χ := AlgHom.id k A') (χ' := ψ) (fun _ ↦ rfl) κ
  refine ⟨h, fun σ ↦ ⟨fun e ↦ algHom_ext_of_hom φ (fun x ↦ ?_) ?_, fun e ↦ ?_⟩⟩
  · simp [HomAlong.map_algebraMap]
  · rw [AlgHom.comp_assoc, hh, e, AlgHom.id_comp]
  · rw [← hh, ← AlgHom.comp_assoc, e, AlgHom.id_comp]

variable {κ φ} {τ τ' : HomAlong i (AlgHom.id k A') E' V'}

/-- A moved section is a section. -/
theorem move_comp_eq (h : τ.toAlgHom.comp κ.toAlgHom = φ.toAlgHom) (g : twistedPoints i r V') :
    (τ.move g).toAlgHom.comp κ.toAlgHom = φ.toAlgHom := by
  obtain ⟨h', e⟩ := exists_comp_iff (i := i) κ φ
  exact (e _).2 (h'.move_comp ((e τ).1 h) g)

/-- Two sections differ by one twisted point. -/
theorem existsUnique_move_eq_of_comp (h : τ.toAlgHom.comp κ.toAlgHom = φ.toAlgHom)
    (h' : τ'.toAlgHom.comp κ.toAlgHom = φ.toAlgHom) :
    ∃! g : twistedPoints i r V', τ.move g = τ' := by
  obtain ⟨κ', e⟩ := exists_comp_iff (i := i) κ φ
  exact κ'.existsUnique_move_eq ((e τ).1 h) ((e τ').1 h')

/-- Images of sections over a chart are sections. -/
theorem map_comp_eq {B B' : Type u} [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B']
    {χ : B →ₐ[k] A} {χ' : B' →ₐ[k] A'} {ω : B →ₐ[k] B'} {W : AffineTorsor k L B}
    {W' : AffineTorsor k L B'} {κ : HomAlong r χ W E} {κ' : HomAlong r χ' W' E'}
    {φ : AffineTorsor.Hom χ W V} {φ' : AffineTorsor.Hom χ' W' V'} (c : AffineTorsor.Hom ω W W')
    (hκ : κ'.toAlgHom.comp c.toAlgHom = a.toAlgHom.comp κ.toAlgHom)
    (hφ : φ'.toAlgHom.comp c.toAlgHom = b.toAlgHom.comp φ.toAlgHom)
    (h : σ.toAlgHom.comp κ.toAlgHom = φ.toAlgHom) :
    (σ.map a b).toAlgHom.comp κ'.toAlgHom = φ'.toAlgHom := by
  refine algHom_ext_of_hom c (fun x ↦ ?_) ?_
  · simp [HomAlong.map_algebraMap, φ'.map_algebraMap]
  · rw [AlgHom.comp_assoc, hκ, ← AlgHom.comp_assoc, map_comp, AlgHom.comp_assoc, h, hφ]

/-- Maps along the two maps of groups of a retraction compose to maps of torsors. -/
theorem isEquivariant_comp (hir : ∀ x, i (r x) = x) {W : AffineTorsor k L A}
    (σ : HomAlong i (AlgHom.id k A) E V) (κ : HomAlong r (AlgHom.id k A) W E) :
    W.coaction.IsEquivariant V.coaction (σ.toAlgHom.comp κ.toAlgHom).toLinearMap := by
  refine LinearMap.ext fun x ↦ ?_
  have h := congrArg (Algebra.TensorProduct.map σ.toAlgHom (i : H →ₐ[k] L)) (κ.coact_apply x)
  rw [← σ.coact_apply] at h
  refine Eq.trans ?_ h.symm
  change (σ.toAlgHom.comp κ.toAlgHom).toLinearMap.rTensor L (W.coaction.coact x) = _
  induction W.coaction.coact x using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul y c => simp [hir]

variable [Algebra.FinitePresentation k H] [Algebra.FinitePresentation k L]

/-- An induced torsor retracts onto the torsor it is induced from. -/
theorem exists_comp_eq_id (hir : ∀ x, i (r x) = x) (σ : HomAlong i (AlgHom.id k A) E V) :
    ∃ h : HomAlong r (AlgHom.id k A) V E, σ.toAlgHom.comp h.toAlgHom = AlgHom.id k V.A := by
  obtain ⟨W, ⟨κ⟩⟩ := exists_homAlong r E
  let f : AffineTorsor.Hom (AlgHom.id k A) W V := ⟨σ.toAlgHom.comp κ.toAlgHom,
    isEquivariant_comp hir σ κ, fun a ↦ by simp [HomAlong.map_algebraMap]⟩
  exact ⟨κ.compHom (f.inv fun _ ↦ rfl) fun _ ↦ rfl, AlgHom.ext fun x ↦
    f.apply_inv_apply (fun _ ↦ rfl) x⟩

end HomAlong

end LanglandsSpectral
