/-
Continuation maps at near times for classes which are not torsion.
-/
import Canon.Lemmas.MonopoleFloer.Levels.NearContinuation
import Canon.Lemmas.MonopoleFloer.Levels.ReducibleDegree
import Canon.Lemmas.MonopoleFloer.Levels.TorsionPeriod

/-!
# Continuation maps for classes which are not torsion

If the first Chern class is not torsion, all monopoles have gauge transforms of low degree.  So the
complex in low degrees is the whole one, and the continuation maps at near times are maps between
the complexes in low degrees.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.exists_continuation_of_not_hasFlatConnection`
-/

open MonopoleFloer Set Manifold
open scoped Manifold ContDiff
open FurtherProofs.AdmissibleFloer (mapOfMatrix)

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- Maps with the same matrix for other names of the generators. -/
private theorem domLCongr_mapOfMatrix {α β : Type*} (e : α ≃ β) {f : α → α → ℤ} {g : β → β → ℤ}
    (h : ∀ a b, f a b = g (e a) (e b)) (x : α →₀ ℤ) :
    (Finsupp.domLCongr e : _ ≃ₗ[ℤ] _) (mapOfMatrix f x) =
      mapOfMatrix g ((Finsupp.domLCongr e : _ ≃ₗ[ℤ] _) x) := by
  let E : (α →₀ ℤ) ≃ₗ[ℤ] (β →₀ ℤ) := Finsupp.domLCongr e
  suffices h1 : E.toLinearMap ∘ₗ mapOfMatrix f = mapOfMatrix g ∘ₗ E.toLinearMap from congr($h1 x)
  refine Finsupp.lhom_ext fun a c => ?_
  have h2 : E (∑ᶠ b, .single b (f a b)) = ∑ᶠ b, .single b (g (e a) b) := by
    refine (E.toAddMonoidHom.map_finsum_of_injective E.injective _).trans ?_
    refine Eq.trans (finsum_congr fun b => ?_) (finsum_comp_equiv e)
    exact (Finsupp.domLCongr_single e b _).trans (congrArg _ (h a b))
  refine (congrArg E (Finsupp.linearCombination_single ℤ c a)).trans ((E.map_smul c _).trans ?_)
  rw [h2]
  exact ((congrArg (mapOfMatrix g) (Finsupp.domLCongr_single e a c)).trans
    (Finsupp.linearCombination_single ℤ c (e a))).symm

private theorem conj_single {α β α' β' : Type*} (e : α ≃ β) (e' : α' ≃ β')
    (F : (α →₀ ℤ) →ₗ[ℤ] (α' →₀ ℤ)) (a : α) (b : α') :
    ((Finsupp.domLCongr e' : _ ≃ₗ[ℤ] _).toLinearMap ∘ₗ F ∘ₗ
      (Finsupp.domLCongr e : _ ≃ₗ[ℤ] _).symm.toLinearMap) (.single (e a) 1) (e' b) =
        F (.single a 1) b := by
  have h : (Finsupp.domLCongr e : _ ≃ₗ[ℤ] _).symm (.single (e a) 1) = .single a (1 : ℤ) :=
    (LinearEquiv.symm_apply_eq _).2 (Finsupp.domLCongr_single e a 1).symm
  refine (congrArg (fun x => (Finsupp.domLCongr e' : _ ≃ₗ[ℤ] _) (F x) (e' b)) h).trans ?_
  simp

section

variable {C C' C₁ C₁' : Type*} [AddCommGroup C] [AddCommGroup C'] [AddCommGroup C₁]
  [AddCommGroup C₁'] (E : C ≃ₗ[ℤ] C₁) (E' : C' ≃ₗ[ℤ] C₁') {F : C →ₗ[ℤ] C'} {G : C' →ₗ[ℤ] C}
  {H d U : Module.End ℤ C} {d' U' : Module.End ℤ C'} {d₁ U₁ : Module.End ℤ C₁}
  {d₁' U₁' : Module.End ℤ C₁'} (h1 : ∀ y, E (d y) = d₁ (E y)) (h2 : ∀ y, E' (d' y) = d₁' (E' y))

include h1 h2 in
private theorem conj_differential (h : ∀ x, F (d x) = d' (F x)) (x : C₁) :
    (E'.toLinearMap ∘ₗ F ∘ₗ E.symm.toLinearMap) (d₁ x) =
      d₁' ((E'.toLinearMap ∘ₗ F ∘ₗ E.symm.toLinearMap) x) := by
  obtain ⟨y, rfl⟩ := E.surjective x
  simp [← h1, ← h2, h]

include h1 in
private theorem conj_comp_sub (h : ∀ x, G (F x) - x = d (H x) + H (d x)) (x : C₁) :
    (E.toLinearMap ∘ₗ G ∘ₗ E'.symm.toLinearMap)
        ((E'.toLinearMap ∘ₗ F ∘ₗ E.symm.toLinearMap) x) - x =
      d₁ ((E.toLinearMap ∘ₗ H ∘ₗ E.symm.toLinearMap) x) +
        (E.toLinearMap ∘ₗ H ∘ₗ E.symm.toLinearMap) (d₁ x) := by
  obtain ⟨y, rfl⟩ := E.surjective x
  simpa [← h1] using congr(E $(h y))

include h1 h2 in
private theorem conj_action (h3 : ∀ y, E (U y) = U₁ (E y)) (h4 : ∀ y, E' (U' y) = U₁' (E' y))
    (h : ∀ x, d x = 0 → F (U x) - U' (F x) ∈ LinearMap.range d') {x : C₁} (hx : d₁ x = 0) :
    (E'.toLinearMap ∘ₗ F ∘ₗ E.symm.toLinearMap) (U₁ x) -
      U₁' ((E'.toLinearMap ∘ₗ F ∘ₗ E.symm.toLinearMap) x) ∈ LinearMap.range d₁' := by
  obtain ⟨y, rfl⟩ := E.surjective x
  obtain ⟨z, hz⟩ := h y (E.injective (by rw [h1, hx, map_zero]))
  refine ⟨E' z, ?_⟩
  simp [← h2, ← h3, ← h4, hz]

end

namespace SliceDatum

variable {D D' : SliceDatum} {m m' : ℤ} (hA : D.allowed = univ)
  (hf : ¬ HasFlatConnection D.isLocalFrameOn D.field) (hA' : D'.allowed = univ)
  (hf' : ¬ HasFlatConnection D'.isLocalFrameOn D'.field)

include hA hf in
private theorem exists_mem_allowed_iff
    (a : MonopoleFloer.CriticalClass D.isLocalFrameOn D.field D.perturbation) :
    (∃ x ∈ D.allowed, a.IsRepresentedBy _ _ _ (blowUp D.frame x)) ↔
      ∃ x ∈ (D.upTo m).allowed, a.IsRepresentedBy _ _ _ (blowUp D.frame x) := by
  refine exists_congr fun x => and_congr_left fun h => iff_of_true (hA ▸ mem_univ x) ?_
  exact mem_allowed_upTo hf (isMonopole_of_isCriticalPoint h.choose).smooth m

/-- All classes are allowed. -/
private def equivUpTo : D.CriticalClass ≃ (D.upTo m).CriticalClass :=
  Equiv.subtypeEquivRight (exists_mem_allowed_iff hA hf)

include hA hf in
private theorem IsRegular.of_upTo (hr : (D.upTo m).IsRegular) : D.IsRegular where
  isMorse := hr.isMorse
  spinor_ne_zero _ hx := hr.spinor_ne_zero (mem_allowed_upTo hf hx.smooth m) hx
  isRegular a b := hr.isRegular (equivUpTo hA hf a) (equivUpTo hA hf b)
  mem_allowed _ _ := hA ▸ mem_univ _

private theorem isNext_upTo {j : ℤ} {η : ℝ} {a : D.CriticalClass} {b : D'.CriticalClass}
    (h : D.IsNext D' j η a b) : (D.upTo m).IsNext (D'.upTo m') j η (equivUpTo hA hf a)
      (equivUpTo hA' hf' b) := by
  obtain ⟨x, y, k, rfl, rfl, hx, hy, hv⟩ := h
  exact ⟨⟨x.1, x.2.1, mem_allowed_upTo hf x.2.smooth m⟩,
    ⟨y.1, y.2.1, mem_allowed_upTo hf' y.2.smooth m'⟩, k, Subtype.ext rfl, Subtype.ext rfl, hx, hy,
      hv⟩

private theorem domLCongr_differential (d : D.OrientationData) (x : D.CriticalClass →₀ ℤ) :
    (Finsupp.domLCongr (equivUpTo (m := m) hA hf) : _ ≃ₗ[ℤ] _) (D.differential d x) =
      (D.upTo m).differential d ((Finsupp.domLCongr (equivUpTo hA hf) : _ ≃ₗ[ℤ] _) x) :=
  domLCongr_mapOfMatrix (equivUpTo hA hf) (f := fun a b => integralRigid d a.1 b.1)
    (g := fun a b => integralRigid d a.1 b.1) (fun _ _ => rfl) x

private theorem domLCongr_integralCut (d : D.OrientationData) {p : D.Slice}
    (σ : {σ // IsGenericSection D.isLocalFrameOn D.field D.perturbation p σ})
    (x : D.CriticalClass →₀ ℤ) :
    (Finsupp.domLCongr (equivUpTo (m := m) hA hf) : _ ≃ₗ[ℤ] _)
        (mapOfMatrix (fun a b : D.CriticalClass => integralCut d σ a b) x) =
      mapOfMatrix (fun a b : (D.upTo m).CriticalClass => integralCut d σ a.1 b.1)
        ((Finsupp.domLCongr (equivUpTo hA hf) : _ ≃ₗ[ℤ] _) x) :=
  domLCongr_mapOfMatrix (equivUpTo hA hf) (f := fun a b => integralCut d σ a.1 b.1)
    (g := fun a b => integralCut d σ a.1 b.1) (fun _ _ => rfl) x

/-- **Invertible maps** between the complexes of all classes and those of low degrees. -/
private theorem isInvertibleOn_upTo (hr : (D.upTo m).IsRegular) (d : D.OrientationData)
    (hr' : (D'.upTo m').IsRegular) (d' : D'.OrientationData) {η : ℝ} {F G H}
    (h : ((IsRegular.of_upTo hA hf hr).counted d).IsInvertibleOn
      ((IsRegular.of_upTo hA' hf' hr').counted d') IsNext η ⊤ F G H) :
    let E : _ ≃ₗ[ℤ] _ := Finsupp.domLCongr (equivUpTo (m := m) hA hf)
    let E' : _ ≃ₗ[ℤ] _ := Finsupp.domLCongr (equivUpTo (m := m') hA' hf')
    (hr.counted d).IsInvertibleOn (hr'.counted d') IsNext η ⊤
      (E'.toLinearMap ∘ₗ F ∘ₗ E.symm.toLinearMap) (E.toLinearMap ∘ₗ G ∘ₗ E'.symm.toLinearMap)
        (E.toLinearMap ∘ₗ H ∘ₗ E.symm.toLinearMap) := by
  intro E E'
  have h1 := domLCongr_differential (m := m) hA hf d
  have h2 := domLCongr_differential (m := m') hA' hf' d'
  refine ⟨fun {x} _ => conj_differential E E' h1 h2 (fun x => h.map_differential trivial) x,
    fun {x} _ => conj_comp_sub E E' h1 (fun x => h.comp_sub trivial) x, fun {p p'} σ σ' {x} _ h0 =>
      conj_action E E' h1 h2 (domLCongr_integralCut hA hf d σ) (domLCongr_integralCut hA' hf' d' σ')
        (fun x hx => h.map_action σ σ' trivial hx) h0, fun {a b} hab => ?_, fun {a b} hab => ?_⟩
  · obtain ⟨a, rfl⟩ := (equivUpTo (m := m) hA hf).surjective a
    obtain ⟨b, rfl⟩ := (equivUpTo (m := m') hA' hf').surjective b
    exact isNext_upTo _ _ _ _ (h.relation fun h' => hab ((conj_single _ _ F a b).trans h'))
  · obtain ⟨a, rfl⟩ := (equivUpTo (m := m) hA hf).surjective a
    obtain ⟨b, rfl⟩ := (equivUpTo (m := m) hA hf).surjective b
    exact isNext_upTo _ _ _ _ (h.relation_homotopy fun h' => hab ((conj_single _ _ H a b).trans h'))

end SliceDatum

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] (P : DataPath Y)

/-- **Continuation maps** at near times if the first Chern class is not torsion, in terms of the
complexes in low degrees. -/
theorem exists_continuation_of_not_hasFlatConnection {t : ℝ}
    (hf : ¬ HasFlatConnection (P.datum t).isLocalFrameOn (P.datum t).field) {η : ℝ} (hη : 0 < η) :
    ∃ ρ > 0, ∀ {s s'}, |s - t| < ρ → |s' - t| < ρ →
      ∀ {q q'} {hq : IsTame (P.datum s).isLocalFrameOn (P.datum s).field q}
        {hq' : IsTame (P.datum s').isLocalFrameOn (P.datum s').field q'},
        (P.datum s).IsSmallChange ρ q → (P.datum s').IsSmallChange ρ q' → ∀ {m m' : ℤ}
          (hr : (((P.datum s).perturb hq).upTo m).IsRegular) d
          (hr' : (((P.datum s').perturb hq').upTo m').IsRegular) d', ∃ F G H H',
            (hr.counted d).IsInvertibleOn (hr'.counted d') SliceDatum.IsNext η ⊤ F G H ∧
              (hr'.counted d').IsInvertibleOn (hr.counted d) SliceDatum.IsNext η ⊤ G F H' := by
  obtain ⟨ρ, hρ, h⟩ := exists_continuation (P.isControl_isNext t) hη one_pos
  refine ⟨ρ, hρ, fun {s s'} hs hs' {q q' hq hq'} hqs hqs' {m m'} hr d hr' d' => ?_⟩
  have h1 (s : ℝ) : ¬ HasFlatConnection (P.datum s).isLocalFrameOn (P.datum s).field :=
    fun h => hf (hasFlatConnection_of_eq rfl h)
  obtain ⟨L, -, Q, hQ, G, H, H', h2, h3⟩ := h hs hs' hqs hqs'
    (SliceDatum.IsRegular.of_upTo rfl (h1 s) hr) d (SliceDatum.IsRegular.of_upTo rfl (h1 s') hr') d'
  exact ⟨_, _, _, _,
    SliceDatum.isInvertibleOn_upTo (D := (P.datum s).perturb hq) (D' := (P.datum s').perturb hq')
      rfl (h1 s) rfl (h1 s') hr d hr' d' h2,
    SliceDatum.isInvertibleOn_upTo (D := (P.datum s').perturb hq') (D' := (P.datum s).perturb hq)
      rfl (h1 s') rfl (h1 s) hr' d' hr d h3⟩

end DataPath

end FurtherProofs.MonopoleKnot
