import Canon.Lemmas.AffineGroup.Torsor.LiftTrivialisation
import Canon.Lemmas.ClassicalLanglands.BunG.Frames.BaseChange
import Canon.Lemmas.ClassicalLanglands.SquareRoot.Tangent
import Canon.Lemmas.MainEquivalence.DeepBundles.TwistedPoints

/-!
# Families of torsors glued from frames

A section of a torsor is a frame, and maps of torsors with sections are given by their values on the
sections. So a family of torsors on a two-chart curve with sections on both charts is given by the
point of the group over the overlap that compares the sections.

## Main definitions

* `ClassicalLanglands.BunG.TwoChartTorsor.IsGluedFrame`: frames with a transition.

## Main results

* `HopfAlgebra.AffineTorsor.exists_hom_of_section`: sections give a map of torsors.
* `ClassicalLanglands.BunG.TwoChartTorsor.exists_isGluedFrame`: every point is a transition.
* `ClassicalLanglands.BunG.TwoChartTorsor.IsGluedFrame.exists_hom`: frames with the same transition
  give a map of families.
-/

noncomputable section

open HopfAlgebra TensorProduct RightComodule WithConv
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace HopfAlgebra.AffineTorsor

variable {k H B B' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  [CommRing B'] [Algebra k B'] {P : AffineTorsor k H B} {P' : AffineTorsor k H B'} {ψ : B →ₐ[k] B'}

/-- The universal point carries a section to the identity. -/
theorem exists_act_section {s : P →ₐ[k] B} (hs : ∀ b, s (algebraMap B P b) = b) :
    ∃ φ : Hom (Algebra.ofId k B) (unit k H) P,
      P.act (P.baseMap.comp s) (homPoint φ) = AlgHom.id k P.A ∧
        pointsMap k H s (homPoint φ) = 1 := by
  obtain ⟨φ, hφ⟩ := exists_hom_unit_of_section P { s with commutes' := hs }
  have hφ' : P.act (P.baseMap.comp s) (homPoint φ) = AlgHom.id k P.A := hφ
  refine ⟨φ, hφ', (P.existsUnique_act_eq s s fun _ ↦ rfl).unique ?_ (P.act_one s)⟩
  have h := congrArg s.comp hφ'
  rw [comp_act, ← AlgHom.comp_assoc] at h
  rwa [show s.comp P.baseMap = AlgHom.id k B from AlgHom.ext hs, AlgHom.id_comp] at h

/-- The action of points commutes with maps of torsors. -/
theorem Hom.act_comp (f : Hom ψ P P') {L : Type u} [CommRing L] [Algebra k L] (x : P' →ₐ[k] L)
    (g : Points k H L) : (P'.act x g).comp f.toAlgHom = P.act (x.comp f.toAlgHom) g :=
  P.isAlgebraCoaction.act_comp_of_isEquivariant P'.isAlgebraCoaction f.isEquivariant x g

/-- Maps of torsors that agree on a section are equal. -/
theorem Hom.eq_of_section {s' : P' →ₐ[k] B'} (hs' : ∀ b, s' (algebraMap B' P' b) = b)
    {f g : Hom ψ P P'} (h : s'.comp f.toAlgHom = s'.comp g.toAlgHom) : f = g := by
  obtain ⟨φ, hφ, -⟩ := exists_act_section hs'
  have h' (f : Hom ψ P P') :
      f.toAlgHom = P.act (P'.baseMap.comp (s'.comp f.toAlgHom)) (homPoint φ) := by
    rw [← AlgHom.comp_assoc, ← f.act_comp, hφ, AlgHom.id_comp]
  exact Hom.ext (by rw [h' f, h' g, h])

/-- **Sections give a map of torsors.** -/
theorem exists_hom_of_section (ψ : B →ₐ[k] B') {s : P →ₐ[k] B}
    (hs : ∀ b, s (algebraMap B P b) = b) {s' : P' →ₐ[k] B'}
    (hs' : ∀ b, s' (algebraMap B' P' b) = b) :
    ∃ f : Hom ψ P P', s'.comp f.toAlgHom = ψ.comp s := by
  obtain ⟨φ, hφ, hφs⟩ := exists_act_section hs
  obtain ⟨φ', -, hφs'⟩ := exists_act_section hs'
  obtain ⟨f, hf, -⟩ := φ.existsUnique_extend (χ := ψ) (fun b ↦ (ψ.commutes b).symm) φ'
  refine ⟨f, φ.algHom_ext (fun a ↦ ?_) fun b ↦ ?_⟩
  · refine (congrArg s' (DFunLike.congr_fun hf a)).trans ?_
    refine (DFunLike.congr_fun (congrArg Points.toAlgHom hφs') a).trans ?_
    exact (ψ.commutes _).symm.trans
      (congrArg ψ (DFunLike.congr_fun (congrArg Points.toAlgHom hφs) a).symm)
  · rw [AlgHom.comp_apply, f.map_algebraMap, hs', AlgHom.comp_apply, hs]

end HopfAlgebra.AffineTorsor

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H R R' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']

/-- **A frame with transition `g`**: a section over the overlap that extends to the first chart,
such that its translate by `g` extends to the second. -/
structure IsGluedFrame (T : TwoChartTorsor H C R) (s : T.P →ₐ[k] R ⊗[k] C.A)
    (g : Points k H (R ⊗[k] C.A)) : Prop where
  apply_algebraMap : ∀ b, s (algebraMap _ T.P b) = b
  exists_extension₀ : ∃ s₀ : T.P₀ →ₐ[k] R ⊗[k] C.A₀, (∀ b, s₀ (algebraMap _ T.P₀ b) = b) ∧
    s.comp T.ι₀.toAlgHom = ((C.res₀ R).restrictScalars k).comp s₀
  exists_extension₁ : ∃ s₁ : T.P₁ →ₐ[k] R ⊗[k] C.A₁, (∀ b, s₁ (algebraMap _ T.P₁ b) = b) ∧
    (T.P.act s g).comp T.ι₁.toAlgHom = ((C.res₁ R).restrictScalars k).comp s₁

/-- Every point of the group over the overlap is a transition. -/
theorem exists_isGluedFrame (g : Points k H (R ⊗[k] C.A)) :
    ∃ (T : TwoChartTorsor H C R) (s : T.P →ₐ[k] R ⊗[k] C.A), T.IsGluedFrame s g := by
  have h (B : Type u) [CommRing B] [Algebra k B] : ∃ (P : AffineTorsor k H B) (s : P →ₐ[k] B),
      ∀ b, s (algebraMap B P b) = b := by
    obtain ⟨s, hs, -⟩ := AffineTorsor.exists_section_of_hom_unit
      ((AffineTorsor.unit k H).baseChangeHom (Algebra.ofId k B))
    exact ⟨_, s, hs⟩
  obtain ⟨P₀, s₀, h₀⟩ := h (R ⊗[k] C.A₀)
  obtain ⟨P₁, s₁, h₁⟩ := h (R ⊗[k] C.A₁)
  obtain ⟨P, s, hs⟩ := h (R ⊗[k] C.A)
  obtain ⟨ι₀, hι₀⟩ := AffineTorsor.exists_hom_of_section ((C.res₀ R).restrictScalars k) h₀ hs
  obtain ⟨ι₁, hι₁⟩ := AffineTorsor.exists_hom_of_section ((C.res₁ R).restrictScalars k) h₁
    (s' := P.act s g) fun b ↦ (P.act_algebraMap s g b).trans (hs b)
  exact ⟨⟨P₀, P₁, P, ι₀, ι₁⟩, s, hs, ⟨s₀, h₀, hι₀⟩, s₁, h₁, hι₁⟩

variable {T : TwoChartTorsor H C R} {T' : TwoChartTorsor H C R'} {s : T.P →ₐ[k] R ⊗[k] C.A}
  {s' : T'.P →ₐ[k] R' ⊗[k] C.A} {g : Points k H (R ⊗[k] C.A)} {g' : Points k H (R' ⊗[k] C.A)}

/-- Another frame on the charts. -/
theorem IsGluedFrame.act (h : T.IsGluedFrame s g) (u₀ : Points k H (R ⊗[k] C.A₀))
    (u₁ : Points k H (R ⊗[k] C.A₁)) :
    T.IsGluedFrame (T.P.act s (pointsMap k H ((C.res₀ R).restrictScalars k) u₀))
      ((pointsMap k H ((C.res₀ R).restrictScalars k) u₀)⁻¹ * g *
        pointsMap k H ((C.res₁ R).restrictScalars k) u₁) := by
  obtain ⟨hs, ⟨s₀, h₀, hs₀⟩, s₁, h₁, hs₁⟩ := h
  refine ⟨fun b ↦ (T.P.act_algebraMap _ _ b).trans (hs b),
    ⟨T.P₀.act s₀ u₀, fun b ↦ (T.P₀.act_algebraMap _ _ b).trans (h₀ b), ?_⟩,
    T.P₁.act s₁ u₁, fun b ↦ (T.P₁.act_algebraMap _ _ b).trans (h₁ b), ?_⟩
  · rw [T.ι₀.act_comp, AffineTorsor.comp_act, hs₀]
  · rw [← AffineTorsor.act_mul, mul_assoc, mul_inv_cancel_left, AffineTorsor.act_mul,
      T.ι₁.act_comp, AffineTorsor.comp_act, hs₁]

/-- **Frames with the same transition give a map of families.** -/
theorem IsGluedFrame.exists_hom (h : T.IsGluedFrame s g) (h' : T'.IsGluedFrame s' g')
    (f : R →ₐ[k] R') (hg : pointsMap k H (Algebra.TensorProduct.map f (AlgHom.id k C.A)) g = g') :
    ∃ φ : Hom f T T', s'.comp φ.map = (Algebra.TensorProduct.map f (AlgHom.id k C.A)).comp s := by
  obtain ⟨hs, ⟨s₀, h₀, hs₀⟩, s₁, h₁, hs₁⟩ := h
  obtain ⟨hs', ⟨s₀', h₀', hs₀'⟩, s₁', h₁', hs₁'⟩ := h'
  obtain ⟨φ₀, hφ₀⟩ := AffineTorsor.exists_hom_of_section
    (Algebra.TensorProduct.map f (AlgHom.id k C.A₀)) h₀ h₀'
  obtain ⟨φ₁, hφ₁⟩ := AffineTorsor.exists_hom_of_section
    (Algebra.TensorProduct.map f (AlgHom.id k C.A₁)) h₁ h₁'
  obtain ⟨φ, hφ⟩ := AffineTorsor.exists_hom_of_section
    (Algebra.TensorProduct.map f (AlgHom.id k C.A)) hs hs'
  have c₀ : φ.comp T.ι₀ (χ := (Algebra.TensorProduct.map f (AlgHom.id k C.A)).comp
      ((C.res₀ R).restrictScalars k)) (fun _ ↦ rfl) = T'.ι₀.comp φ₀ (map_res C.i₀ f) := by
    refine AffineTorsor.Hom.eq_of_section hs' (AlgHom.ext fun a ↦ ?_)
    refine (DFunLike.congr_fun hφ _).trans ((congrArg _ (DFunLike.congr_fun hs₀ a)).trans
      ((map_res C.i₀ f _).trans ?_))
    exact (congrArg _ (DFunLike.congr_fun hφ₀ a)).symm.trans (DFunLike.congr_fun hs₀' _).symm
  have c₁ : φ.comp T.ι₁ (χ := (Algebra.TensorProduct.map f (AlgHom.id k C.A)).comp
      ((C.res₁ R).restrictScalars k)) (fun _ ↦ rfl) = T'.ι₁.comp φ₁ (map_res C.i₁ f) := by
    have hφ' := φ.act_comp s' g'
    rw [hφ, ← hg, ← AffineTorsor.comp_act, hg] at hφ'
    refine AffineTorsor.Hom.eq_of_section (s' := T'.P.act s' g')
      (fun b ↦ (T'.P.act_algebraMap _ _ b).trans (hs' b)) (AlgHom.ext fun a ↦ ?_)
    refine (DFunLike.congr_fun hφ' _).trans ((congrArg _ (DFunLike.congr_fun hs₁ a)).trans
      ((map_res C.i₁ f _).trans ?_))
    exact (congrArg _ (DFunLike.congr_fun hφ₁ a)).symm.trans (DFunLike.congr_fun hs₁' _).symm
  exact ⟨⟨φ₀.toAlgHom, φ₁.toAlgHom, φ.toAlgHom, φ₀.map_algebraMap, φ₁.map_algebraMap,
    φ.map_algebraMap, φ₀.isEquivariant, φ₁.isEquivariant, φ.isEquivariant,
    congrArg AffineTorsor.Hom.toAlgHom c₀, congrArg AffineTorsor.Hom.toAlgHom c₁⟩, hφ⟩

end ClassicalLanglands.BunG.TwoChartTorsor
