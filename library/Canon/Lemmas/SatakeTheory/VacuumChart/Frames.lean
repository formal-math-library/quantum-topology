import Canon.Lemmas.AffineGroup.Torsor.LiftTrivialisation
import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.FamilyReduction
import Canon.Lemmas.SatakeTheory.VacuumChart.TwistedFamily

/-!
# Families of torsors with sections on the two charts

A family of torsors on a two-chart curve that has sections on the two charts is determined by their
quotient on the overlap, its transition.

## Main definition

* `ClassicalLanglands.BunG.TwoChartTorsor.Frame`: sections with a given transition.

## Main results

* `HopfAlgebra.AffineTorsor.exists_hom_of_section`: torsors with sections are isomorphic.
* `ClassicalLanglands.BunG.TwoChartTorsor.Frame.exists_hom`: the transition determines the family.
* `ClassicalLanglands.BunG.TwoChartTorsor.Frame.exists_ofReduction`,
  `ClassicalLanglands.BunG.TwoChartTorsor.Frame.exists_map`,
  `ClassicalLanglands.BunG.TwoChartTorsor.Frame.exists_twist`: sections of reductions, after a
  change of the parameters, and of twisted families.
-/

noncomputable section

open TensorProduct RightComodule WithConv
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)
open LanglandsSpectral (FamilyAlong)

universe u

namespace HopfAlgebra.AffineTorsor

variable {k H B B' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  [CommRing B'] [Algebra k B']

/-- Maps of torsors are determined by their values on a section. -/
theorem Hom.ext_of_section {T : AffineTorsor k H B} {T' : AffineTorsor k H B'} {ψ : B →ₐ[k] B'}
    (s : T'.A →ₐ[B'] B') {f g : Hom ψ T T'} (h : ∀ a, s (f.toAlgHom a) = s (g.toAlgHom a)) :
    f = g := by
  obtain ⟨φ, hφ⟩ := exists_hom_unit_of_section T' s
  have key (f : Hom ψ T T') := (congrArg (·.comp f.toAlgHom) hφ).symm.trans
    (T.isAlgebraCoaction.act_comp_of_isEquivariant T'.isAlgebraCoaction f.isEquivariant
      (T'.baseMap.comp (s.restrictScalars k)) _)
  refine Hom.ext ((key f).trans (Eq.trans ?_ (key g).symm))
  exact congrArg (T.isAlgebraCoaction.act · _)
    (AlgHom.ext fun a => congrArg (algebraMap B' T'.A) (h a))

/-- Torsors with sections are isomorphic. -/
theorem exists_hom_of_section {T T' : AffineTorsor k H B} (s : T.A →ₐ[B] B) (s' : T'.A →ₐ[B] B) :
    ∃ f : Hom (AlgHom.id k B) T T', ∀ a, s' (f.toAlgHom a) = s a := by
  have key {T : AffineTorsor k H B} (s : T.A →ₐ[B] B) : ∃ φ : Hom (Algebra.ofId k B) (unit k H) T,
      toConv ((s.restrictScalars k).comp φ.toAlgHom) = 1 := by
    obtain ⟨φ, hφ⟩ := exists_hom_unit_of_section T s
    refine ⟨φ, (T.isTorsor.existsUnique_act_eq (s.restrictScalars k) (s.restrictScalars k)
      fun _ => rfl).unique ?_ (T.isAlgebraCoaction.act_one _)⟩
    have h1 := T.isAlgebraCoaction.comp_act (s.restrictScalars k)
      (T.baseMap.comp (s.restrictScalars k)) (homPoint φ : WithConv (H →ₐ[k] T.A))
    rw [hφ] at h1
    refine Eq.trans ?_ h1.symm
    exact congrArg (T.isAlgebraCoaction.act · _) (AlgHom.ext fun a => (s.commutes (s a)).symm)
  obtain ⟨φ, hφ⟩ := key s
  obtain ⟨φ', hφ'⟩ := key s'
  obtain ⟨e, he, -⟩ := φ.existsUnique_extend (χ := AlgHom.id k B) (χ' := Algebra.ofId k B)
    (fun _ => rfl) φ'
  refine ⟨e, DFunLike.congr_fun (φ.algHom_ext (h := (s'.restrictScalars k).comp e.toAlgHom)
    (h' := s.restrictScalars k) (fun a => ?_) fun b => ?_)⟩
  · have h1 := congrArg (fun f => f.ofConv a) (hφ'.trans hφ.symm)
    exact (congrArg s' (DFunLike.congr_fun he a)).trans h1
  · exact (congrArg s' (e.map_algebraMap b)).trans ((s'.commutes b).trans (s.commutes b).symm)

end HopfAlgebra.AffineTorsor

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H'] [HopfAlgebra k H']
  {C : TwoChartCurve k} {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']

/-- A point of a split torus over the overlap as the transition of a torsor. -/
def torusTransition {Λ : Type u} [AddCommGroup Λ] (t : Multiplicative Λ →* C.A) :
    AddMonoidAlgebra k Λ →ₐ[k] k ⊗[k] C.A :=
  (Algebra.TensorProduct.includeRight : C.A →ₐ[k] k ⊗[k] C.A).comp (AddMonoidAlgebra.lift k C.A Λ t)

/-- Sections of a family of torsors on the two charts that differ by `γ` on the overlap. -/
structure Frame (T : TwoChartTorsor H C R) (γ : H →ₐ[k] R ⊗[k] C.A) where
  /-- The section on the first chart. -/
  sect₀ : T.P₀ →ₐ[R ⊗[k] C.A₀] R ⊗[k] C.A₀
  /-- The section on the second chart. -/
  sect₁ : T.P₁ →ₐ[R ⊗[k] C.A₁] R ⊗[k] C.A₁
  /-- The restriction of the first section to the overlap. -/
  over₀ : T.P →ₐ[R ⊗[k] C.A] R ⊗[k] C.A
  /-- The restriction of the second section to the overlap. -/
  over₁ : T.P →ₐ[R ⊗[k] C.A] R ⊗[k] C.A
  over₀_ι₀ : ∀ a, over₀ (T.ι₀.toAlgHom a) = C.res₀ R (sect₀ a)
  over₁_ι₁ : ∀ a, over₁ (T.ι₁.toAlgHom a) = C.res₁ R (sect₁ a)
  transition : ∀ a, over₁ a = Algebra.TensorProduct.lift (over₀.restrictScalars k) γ
    (fun _ _ ↦ .all _ _) (T.P.coaction.coact a)

namespace Frame

variable {T T' : TwoChartTorsor H C R} {γ : H →ₐ[k] R ⊗[k] C.A}

/-- The second section is the first, moved by the transition. -/
theorem act_over₀ (F : T.Frame γ) : T.P.isAlgebraCoaction.act (F.over₀.restrictScalars k)
    (toConv γ) = F.over₁.restrictScalars k :=
  AlgHom.ext fun a => (F.transition a).symm

/-- **Families with equal transitions are isomorphic**, by a map that takes sections to sections. -/
theorem exists_hom (F : T.Frame γ) (F' : T'.Frame γ) :
    ∃ h : Hom (AlgHom.id k R) T T', ∀ a, F'.over₀ (h.map a) = F.over₀ a := by
  obtain ⟨h₀, e₀⟩ := AffineTorsor.exists_hom_of_section F.sect₀ F'.sect₀
  obtain ⟨h₁, e₁⟩ := AffineTorsor.exists_hom_of_section F.sect₁ F'.sect₁
  obtain ⟨h, e⟩ := AffineTorsor.exists_hom_of_section F.over₀ F'.over₀
  have e' (a : T.P) : F'.over₁ (h.toAlgHom a) = F.over₁ a := by
    refine (DFunLike.congr_fun F'.act_over₀ _).symm.trans (Eq.trans ?_
      (DFunLike.congr_fun F.act_over₀ a))
    refine (DFunLike.congr_fun (T.P.isAlgebraCoaction.act_comp_of_isEquivariant
      T'.P.isAlgebraCoaction h.isEquivariant (F'.over₀.restrictScalars k) (toConv γ)) a).trans ?_
    exact congrArg (T.P.isAlgebraCoaction.act · _ a) (AlgHom.ext e)
  have hid {A : Type u} [CommRing A] [Algebra k A] (b : R ⊗[k] A) :
      Algebra.TensorProduct.map (AlgHom.id k R) (AlgHom.id k A) b = b :=
    DFunLike.congr_fun Algebra.TensorProduct.map_id b
  refine ⟨⟨h₀.toAlgHom, h₁.toAlgHom, h.toAlgHom, fun b => ?_, fun b => ?_, fun b => ?_,
    h₀.isEquivariant, h₁.isEquivariant, h.isEquivariant, ?_, ?_⟩, e⟩
  · rw [hid, h₀.map_algebraMap, AlgHom.id_apply]
  · rw [hid, h₁.map_algebraMap, AlgHom.id_apply]
  · rw [hid, h.map_algebraMap, AlgHom.id_apply]
  · refine congrArg AffineTorsor.Hom.toAlgHom (AffineTorsor.Hom.ext_of_section F'.over₀
      (f := h.comp T.ι₀ fun _ => rfl) (g := T'.ι₀.comp h₀ fun _ => rfl) fun a => ?_)
    exact (e _).trans ((F.over₀_ι₀ a).trans ((congrArg (C.res₀ R) (e₀ a)).symm.trans
      (F'.over₀_ι₀ _).symm))
  · refine congrArg AffineTorsor.Hom.toAlgHom (AffineTorsor.Hom.ext_of_section F'.over₁
      (f := h.comp T.ι₁ fun _ => rfl) (g := T'.ι₁.comp h₁ fun _ => rfl) fun a => ?_)
    exact (e' _).trans ((F.over₁_ι₁ a).trans ((congrArg (C.res₁ R) (e₁ a)).symm.trans
      (F'.over₁_ι₁ _).symm))

/-- Sections of a reduction are sections. -/
theorem exists_ofReduction {π : H →ₐc[k] H'} {U : TwoChartTorsor H' C R} (r : FamilyAlong π T U)
    {γ : H' →ₐ[k] R ⊗[k] C.A} (F : U.Frame γ) :
    ∃ F' : T.Frame (γ.comp (π : H →ₐ[k] H')), ∀ a, F'.over₀ a = F.over₀ (r.hom.toAlgHom a) := by
  have key {B : Type u} [CommRing B] [Algebra k B] {T : AffineTorsor k H B}
      {U : AffineTorsor k H' B} (s : U.A →ₐ[B] B)
      (h : LanglandsSpectral.HomAlong π (AlgHom.id k B) T U) :
      ∃ s' : T.A →ₐ[B] B, ∀ a, s' a = s (h.toAlgHom a) :=
    ⟨{ (s.restrictScalars k).comp h.toAlgHom with
        commutes' := fun b => (congrArg s (h.map_algebraMap b)).trans (s.commutes b) },
      fun _ => rfl⟩
  obtain ⟨s₀, e₀⟩ := key F.sect₀ r.hom₀
  obtain ⟨s₁, e₁⟩ := key F.sect₁ r.hom₁
  obtain ⟨s, e⟩ := key F.over₀ r.hom
  obtain ⟨s', e'⟩ := key F.over₁ r.hom
  refine ⟨⟨s₀, s₁, s, s', fun a => ?_, fun a => ?_, fun a => ?_⟩, e⟩
  · exact (e _).trans ((congrArg F.over₀ (DFunLike.congr_fun r.comm₀ a)).trans
      ((F.over₀_ι₀ _).trans (congrArg (C.res₀ R) (e₀ a).symm)))
  · exact (e' _).trans ((congrArg F.over₁ (DFunLike.congr_fun r.comm₁ a)).trans
      ((F.over₁_ι₁ _).trans (congrArg (C.res₁ R) (e₁ a).symm)))
  · refine (e' a).trans ((F.transition _).trans ((congrArg _ (r.hom.coact_apply a)).trans ?_))
    refine DFunLike.congr_fun (f := (Algebra.TensorProduct.lift (F.over₀.restrictScalars k) γ
      fun _ _ => .all _ _).comp (Algebra.TensorProduct.map r.hom.toAlgHom (π : H →ₐ[k] H')))
      (Algebra.TensorProduct.ext' fun a h => ?_) _
    simp [e]

/-- Sections after a change of the parameters. -/
theorem exists_map {φ : R →ₐ[k] R'} {T' : TwoChartTorsor H C R'} (h : Hom φ T T')
    (F : T.Frame γ) :
    ∃ F' : T'.Frame ((Algebra.TensorProduct.map φ (AlgHom.id k C.A)).comp γ),
      ∀ a, F'.over₀ (h.map a) = Algebra.TensorProduct.map φ (AlgHom.id k C.A) (F.over₀ a) := by
  have key {B B' : Type u} [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B'] {ψ : B →ₐ[k] B'}
      {T : AffineTorsor k H B} {T' : AffineTorsor k H B'} (s : T.A →ₐ[B] B)
      (h : AffineTorsor.Hom ψ T T') : ∃ s' : T'.A →ₐ[B'] B', ∀ a, s' (h.toAlgHom a) = ψ (s a) := by
    obtain ⟨s', hs', -⟩ := h.existsUnique_algHom (ψ.comp (s.restrictScalars k)) (AlgHom.id k B')
      fun b => congrArg ψ (s.commutes b)
    exact ⟨{ s' with commutes' := DFunLike.congr_fun hs'.2 }, DFunLike.congr_fun hs'.1⟩
  obtain ⟨s₀, e₀⟩ := key F.sect₀ h.hom₀
  obtain ⟨s₁, e₁⟩ := key F.sect₁ h.hom₁
  obtain ⟨s, e⟩ := key F.over₀ h.homOverlap
  obtain ⟨s', e'⟩ := key F.over₁ h.homOverlap
  refine ⟨⟨s₀, s₁, s, s', DFunLike.congr_fun (h.hom₀.algHom_ext
    (h := (s.restrictScalars k).comp T'.ι₀.toAlgHom)
    (h' := ((C.res₀ R').restrictScalars k).comp (s₀.restrictScalars k)) (fun a => ?_) fun b => ?_),
    DFunLike.congr_fun (h.hom₁.algHom_ext (h := (s'.restrictScalars k).comp T'.ι₁.toAlgHom)
    (h' := ((C.res₁ R').restrictScalars k).comp (s₁.restrictScalars k)) (fun a => ?_) fun b => ?_),
    DFunLike.congr_fun (h.homOverlap.algHom_ext (h := s'.restrictScalars k)
    (h' := T'.P.isAlgebraCoaction.act (s.restrictScalars k)
      (toConv ((Algebra.TensorProduct.map φ (AlgHom.id k C.A)).comp γ)))
        (fun a => ?_) fun b => ?_)⟩, e⟩
  · exact (congrArg s (DFunLike.congr_fun h.comm₀ a)).symm.trans ((e _).trans
      ((congrArg _ (F.over₀_ι₀ a)).trans ((map_res C.i₀ φ _).trans
        (congrArg (C.res₀ R') (e₀ a)).symm)))
  · exact (congrArg s (T'.ι₀.map_algebraMap b)).trans ((s.commutes _).trans
      (congrArg (C.res₀ R') (s₀.commutes b)).symm)
  · exact (congrArg s' (DFunLike.congr_fun h.comm₁ a)).symm.trans ((e' _).trans
      ((congrArg _ (F.over₁_ι₁ a)).trans ((map_res C.i₁ φ _).trans
        (congrArg (C.res₁ R') (e₁ a)).symm)))
  · exact (congrArg s' (T'.ι₁.map_algebraMap b)).trans ((s'.commutes _).trans
      (congrArg (C.res₁ R') (s₁.commutes b)).symm)
  · have h1 := T.P.isAlgebraCoaction.comp_act (Algebra.TensorProduct.map φ (AlgHom.id k C.A))
      (F.over₀.restrictScalars k) (toConv γ)
    have h2 := T.P.isAlgebraCoaction.act_comp_of_isEquivariant T'.P.isAlgebraCoaction
      h.isEquivariant (s.restrictScalars k)
        (toConv ((Algebra.TensorProduct.map φ (AlgHom.id k C.A)).comp γ))
    rw [F.act_over₀] at h1
    exact (e' a).trans ((DFunLike.congr_fun h1 a).trans ((congrArg (T.P.isAlgebraCoaction.act · _ a)
      (AlgHom.ext fun a => (e a).symm)).trans (DFunLike.congr_fun h2 a).symm))
  · exact (s'.commutes b).trans ((s.commutes b).symm.trans (T'.P.isAlgebraCoaction.act_algebraMap
      T'.P.isTorsor.isInvariantOver (s.restrictScalars k) (toConv _) b).symm)

/-- Sections of a twisted family: the transition is multiplied by the point that moves the first
section by the inverse of the automorphism. -/
theorem exists_twist (F : T.Frame γ)
    (θ : AffineTorsor.Hom (AlgHom.id k (R ⊗[k] C.A)) T.P T.P) {g : H →ₐ[k] R ⊗[k] C.A}
    (hg : ∀ a, F.over₀ a = Algebra.TensorProduct.lift (F.over₀.restrictScalars k) g
      (fun _ _ ↦ .all _ _) (T.P.coaction.coact (θ.toAlgHom a))) :
    ∃ F' : (T.twist θ).Frame ((Algebra.TensorProduct.lift g γ fun _ _ ↦ .all _ _).comp
      (Bialgebra.comulAlgHom k H)), ∀ a : T.P, F'.over₀ a = F.over₀ a := by
  let θ' := θ.inv fun _ => rfl
  let s : T.P →ₐ[R ⊗[k] C.A] R ⊗[k] C.A := { (F.over₁.restrictScalars k).comp θ'.toAlgHom with
    commutes' := fun b => (congrArg F.over₁ (θ'.map_algebraMap b)).trans (F.over₁.commutes b) }
  refine ⟨⟨F.sect₀, F.sect₁, F.over₀, s, F.over₀_ι₀, fun a => ?_, fun a => ?_⟩, fun _ => rfl⟩
  · exact (congrArg F.over₁ (θ.inv_apply_apply (fun _ => rfl) _)).trans (F.over₁_ι₁ a)
  · have h1 := T.P.isAlgebraCoaction.act_comp_of_isEquivariant T.P.isAlgebraCoaction
      θ.isEquivariant (T.P.isAlgebraCoaction.act (F.over₀.restrictScalars k) (toConv g)) (toConv γ)
    rw [T.P.isAlgebraCoaction.act_act, show (T.P.isAlgebraCoaction.act (F.over₀.restrictScalars k)
      (toConv g)).comp θ.toAlgHom = F.over₀.restrictScalars k from AlgHom.ext fun a => (hg a).symm,
      F.act_over₀] at h1
    have h2 : toConv g * toConv γ = toConv ((Algebra.TensorProduct.lift g γ fun _ _ ↦ .all _ _).comp
        (Bialgebra.comulAlgHom k H)) :=
      ofConv_injective (AlgHom.ext fun h => AlgHom.convMul_apply _ _ h)
    rw [h2] at h1
    exact (DFunLike.congr_fun h1 (θ'.toAlgHom a)).symm.trans
      (congrArg (T.P.isAlgebraCoaction.act (F.over₀.restrictScalars k) _)
        (θ.apply_inv_apply (fun _ => rfl) a))

end Frame

end ClassicalLanglands.BunG.TwoChartTorsor
