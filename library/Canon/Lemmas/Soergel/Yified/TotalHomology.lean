import Canon.Lemmas.Soergel.Yified.BoxEquiv
import Canon.Lemmas.Soergel.Yified.BoxSwap
import Canon.Lemmas.Soergel.Yified.Middle
import Canon.Lemmas.Soergel.Yified.Reduction
import Canon.Lemmas.Soergel.Yified.StabilisationHochschild
import Canon.Lemmas.Soergel.Yified.ThetaIdentification
import Canon.Lemmas.Soergel.Yified.TranslationWord
import Canon.Lemmas.Soergel.Yified.XIdentification

/-!
# Triply graded homology as a module over the variables and exterior generators

The triply graded homology of a complex as one module, the homology of Hochschild cohomology, with
the actions of the variables `x i` and of the exterior generators `θ i`. The homotopy equivalences,
the exchange of the two parts of a word and the stabilisations give isomorphisms that match these
actions, strand by strand.

## Main definitions

* `Soergel.BimoduleComplex.TotalHomology`, with `totalPiece`, `totalX` and `totalTheta`.

## Main results

* `Soergel.BimoduleComplex.exists_totalEquiv_of_htpyEquiv`.
* `Soergel.TwistedAction.exists_totalEquiv_tensorComm`.
* `Soergel.BimoduleComplex.exists_totalEquiv_posModel`, `exists_totalEquiv_negModel`.
-/

open TensorProduct

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {m n : ℕ}

/-- The classes of the cycles of one tridegree in the homology of an operator on Hochschild
cohomology. -/
abbrev classPiece {M : BimoduleComplex k n} (D : Module.End k (M.HochschildTotal Finset.univ))
    (a j b : ℤ) : Submodule k (OperatorHomology D) :=
  ((M.hochschildPiece Finset.univ a j b).submoduleOf (LinearMap.ker D)).map
    ((LinearMap.range D).submoduleOf (LinearMap.ker D)).mkQ

/-- Maps of Hochschild cohomology that are homotopy inverse to each other and shift the tridegrees
give an isomorphism of homologies, which carries each operator to one that they intertwine. -/
theorem exists_classEquiv {M : BimoduleComplex k m} {N : BimoduleComplex k n} (u v w : ℤ)
    {D : Module.End k (M.HochschildTotal Finset.univ)}
    {E : Module.End k (N.HochschildTotal Finset.univ)}
    (F : M.HochschildTotal Finset.univ →ₗ[k] N.HochschildTotal Finset.univ)
    (G : N.HochschildTotal Finset.univ →ₗ[k] M.HochschildTotal Finset.univ)
    (hF : E ∘ₗ F = F ∘ₗ D) (hG : D ∘ₗ G = G ∘ₗ E)
    (H : Module.End k (M.HochschildTotal Finset.univ))
    (hGF : G ∘ₗ F - LinearMap.id = D ∘ₗ H + H ∘ₗ D)
    (K : Module.End k (N.HochschildTotal Finset.univ))
    (hFG : F ∘ₗ G - LinearMap.id = E ∘ₗ K + K ∘ₗ E)
    (hFp : ∀ a j b z, z ∈ M.hochschildPiece Finset.univ a j b →
      F z ∈ N.hochschildPiece Finset.univ (a + u) (j + v) (b + w))
    (hGp : ∀ a j b z, z ∈ N.hochschildPiece Finset.univ a j b →
      G z ∈ M.hochschildPiece Finset.univ (a + -u) (j + -v) (b + -w)) :
    ∃ e : OperatorHomology D ≃ₗ[k] OperatorHomology E,
      (∀ a j b : ℤ, (classPiece D a j b).map e.toLinearMap =
        classPiece E (a + u) (j + v) (b + w)) ∧
      ∀ (P : Module.End k (M.HochschildTotal Finset.univ))
        (Q : Module.End k (N.HochschildTotal Finset.univ)), F ∘ₗ P = Q ∘ₗ F →
        ∀ (hP : Commute D P) (hQ : Commute E Q),
          e.toLinearMap ∘ₗ OperatorHomology.act P hP =
            OperatorHomology.act Q hQ ∘ₗ e.toLinearMap := by
  let e := OperatorHomology.mapEquiv F G hF hG H H hGF K K hFG
  refine ⟨e, fun a j b => le_antisymm ?_ fun z hz =>
      ⟨OperatorHomology.map G hG z, ?_, e.apply_symm_apply z⟩,
    fun P Q hPQ hP hQ => (OperatorHomology.map_comp_act F hF hP hQ hPQ.symm).symm⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact OperatorHomology.map_mem_map_mkQ hF (hFp a j b) hz
  · have h := OperatorHomology.map_mem_map_mkQ hG (hGp _ _ _) hz
    rwa [add_neg_cancel_right, add_neg_cancel_right, add_neg_cancel_right] at h

/-- The triply graded homology of a complex as one module. -/
abbrev TotalHomology (M : BimoduleComplex k n) : Type :=
  OperatorHomology (M.hochschildDifferential Finset.univ)

/-- The tridegrees of the triply graded homology. -/
abbrev totalPiece (M : BimoduleComplex k n) (a j b : ℤ) : Submodule k M.TotalHomology :=
  classPiece (M.hochschildDifferential Finset.univ) a j b

theorem commute_hochschildDifferential_wedge (M : BimoduleComplex k n) (i : Fin n) :
    Commute (M.hochschildDifferential Finset.univ) (M.hochschildWedge Finset.univ i) :=
  M.commute_hochschildEnd_hochschildWedge Finset.univ _ i

/-- The action of the variable `x i`. -/
abbrev totalX (M : BimoduleComplex k n) (i : Fin n) : Module.End k M.TotalHomology :=
  OperatorHomology.act _ (TwistedAction.commute_X_hochschildD M Finset.univ i).symm

/-- The action of the exterior generator `θ i`. -/
abbrev totalTheta (M : BimoduleComplex k n) (i : Fin n) : Module.End k M.TotalHomology :=
  OperatorHomology.act _ (M.commute_hochschildDifferential_wedge i)

variable {M N : BimoduleComplex k n}

theorem hochschildDifferential_eq_hochschildHom (M : BimoduleComplex k n) :
    M.hochschildDifferential Finset.univ =
      hochschildHom Finset.univ M M ⟨M.d, (IsBimodHom.d M).mem_biHom⟩ :=
  (hochschildHom_eq_hochschildEnd Finset.univ ⟨M.d, TwistedAction.d_mem_biCentralizer M⟩).symm

theorem hochschildHom_comp_hochschildX (f : biHom M N) (i : Fin n) :
    hochschildHom Finset.univ M N f ∘ₗ TwistedAction.hochschildX M Finset.univ i =
      TwistedAction.hochschildX N Finset.univ i ∘ₗ hochschildHom Finset.univ M N f := by
  rw [TwistedAction.hochschildX, TwistedAction.hochschildX, ← hochschildHom_eq_hochschildEnd,
    ← hochschildHom_eq_hochschildEnd, ← hochschildHom_comp, ← hochschildHom_comp]
  congr 1
  exact Subtype.ext (LinearMap.ext (f.2.1 i))

theorem hochschildHom_chainMap {f : M.carrier →ₗ[k] N.carrier} (hf : f ∈ biHom M N)
    (hd : ∀ v, f (M.d v) = N.d (f v)) :
    N.hochschildDifferential Finset.univ ∘ₗ hochschildHom Finset.univ M N ⟨f, hf⟩ =
      hochschildHom Finset.univ M N ⟨f, hf⟩ ∘ₗ M.hochschildDifferential Finset.univ := by
  rw [hochschildDifferential_eq_hochschildHom, hochschildDifferential_eq_hochschildHom,
    ← hochschildHom_comp, ← hochschildHom_comp]
  congr 1
  exact Subtype.ext (LinearMap.ext fun v => (hd v).symm)

theorem hochschildHom_homotopy {f : M.carrier →ₗ[k] N.carrier} {g : N.carrier →ₗ[k] M.carrier}
    {h : M.carrier →ₗ[k] M.carrier} (hf : f ∈ biHom M N) (hg : g ∈ biHom N M)
    (hh : h ∈ biHom M M) (H : ∀ v, g (f v) - v = M.d (h v) + h (M.d v)) :
    hochschildHom Finset.univ N M ⟨g, hg⟩ ∘ₗ hochschildHom Finset.univ M N ⟨f, hf⟩ -
        LinearMap.id =
      M.hochschildDifferential Finset.univ ∘ₗ hochschildHom Finset.univ M M ⟨h, hh⟩ +
        hochschildHom Finset.univ M M ⟨h, hh⟩ ∘ₗ M.hochschildDifferential Finset.univ := by
  rw [hochschildDifferential_eq_hochschildHom, ← hochschildHom_comp, ← hochschildHom_comp,
    ← hochschildHom_comp, ← map_add, ← hochschildHom_id Finset.univ (M := M), ← map_sub]
  congr 1
  exact Subtype.ext (LinearMap.ext H)

/-- Homotopy equivalent complexes have isomorphic triply graded homologies, with the same actions
of the variables and exterior generators. -/
theorem exists_totalEquiv_of_htpyEquiv (h : HtpyEquiv M N) :
    ∃ e : M.TotalHomology ≃ₗ[k] N.TotalHomology,
      (∀ a j b : ℤ, (M.totalPiece a j b).map e.toLinearMap = N.totalPiece a j b) ∧
      ∀ i, e.toLinearMap ∘ₗ M.totalX i = N.totalX i ∘ₗ e.toLinearMap ∧
        e.toLinearMap ∘ₗ M.totalTheta i = N.totalTheta i ∘ₗ e.toLinearMap := by
  obtain ⟨d⟩ := h
  obtain ⟨e, hp, hn⟩ := exists_classEquiv 0 0 0
    (hochschildHom Finset.univ M N ⟨d.f, d.hf.mem_biHom⟩)
    (hochschildHom Finset.univ N M ⟨d.g, d.hg.mem_biHom⟩)
    (hochschildHom_chainMap d.hf.mem_biHom d.f_d) (hochschildHom_chainMap d.hg.mem_biHom d.g_d)
    _ (hochschildHom_homotopy d.hf.mem_biHom d.hg.mem_biHom d.hh.mem_biHom d.gf)
    _ (hochschildHom_homotopy d.hg.mem_biHom d.hf.mem_biHom d.hh'.mem_biHom d.fg)
    (fun a j b z hz => by
      rw [add_zero j]
      exact hochschildHom_mem_hochschildPiece Finset.univ d.hf hz)
    (fun a j b z hz => by
      rw [neg_zero, add_zero j]
      exact hochschildHom_mem_hochschildPiece Finset.univ d.hg hz)
  exact ⟨e, fun a j b => by simpa only [add_zero] using hp a j b, fun i =>
    ⟨hn _ _ (hochschildHom_comp_hochschildX _ i) _ _,
      hn _ _ (hochschildHom_hochschildWedge Finset.univ _ i) _ _⟩⟩

/-- Endomorphisms of a complex that differ by a null homotopy act alike. -/
theorem act_hochschildEnd_eq {a b h : M.biCentralizer}
    (hd : a.1 - b.1 = (M.d : Module.End k M.carrier) * h.1 + h.1 * M.d)
    (ha : Commute (M.hochschildDifferential Finset.univ) (M.hochschildEnd Finset.univ a))
    (hb : Commute (M.hochschildDifferential Finset.univ) (M.hochschildEnd Finset.univ b)) :
    OperatorHomology.act _ ha = OperatorHomology.act _ hb := by
  refine OperatorHomology.act_eq_of_homotopy ha hb (M.hochschildEnd Finset.univ h)
    (M.hochschildEnd Finset.univ h) ?_
  rw [← map_sub, hochschildDifferential, ← map_mul, ← map_mul, ← map_add]
  exact congrArg _ (Subtype.ext hd)

/-- If `[Δ, theta l]` is the scalar `c l` plus `[d, η l]`, then `∑ c l e l` is null-homotopic on
Hochschild cohomology. -/
theorem exists_wedge_nullHomotopy (M : BimoduleComplex k n) (c : Fin n → k)
    (Δ : Module.End k M.carrier) (η : Fin n → Module.End k M.carrier)
    (hη : ∀ l m, η l * M.theta m - M.theta m * η l = η m * M.theta l - M.theta l * η m)
    (hΔ : ∀ l, Δ * M.theta l - M.theta l * Δ =
      c l • 1 + ((M.d : Module.End k M.carrier) * η l + η l * M.d)) :
    ∃ H : Module.End k (M.HochschildTotal Finset.univ),
      ∑ l, c l • M.hochschildWedge Finset.univ l =
        M.hochschildDifferential Finset.univ * H + H * M.hochschildDifferential Finset.univ := by
  obtain ⟨H, hH⟩ := M.exists_wedge_homotopy (ι := Empty) (κ := Empty) Empty.elim
    (fun i => i.elim) c Δ (fun i => i.elim) η hη hΔ fun i => i.elim
  refine ⟨H, LinearMap.ext fun v => ?_⟩
  have h := congrArg (constantPart Empty (M.HochschildTotal Finset.univ))
    (LinearMap.congr_fun hH ((1 : MvPolynomial Empty k) ⊗ₜ[k] v))
  have hc := fun t => LinearMap.congr_fun (constantPart_comp_extensionDifferential
    (k := k) (ι := Empty) (κ := Empty) Empty.elim (M.hochschildDifferential Finset.univ)
    fun i => M.hochschildEnd Finset.univ (i.elim : M.biCentralizer)) t
  simp only [LinearMap.comp_apply] at hc
  rw [constantPart_scalarEnd, constantPart_one_tmul, LinearMap.add_apply, map_add,
    Module.End.mul_apply, Module.End.mul_apply, hc, constantPart_scalarEnd,
    constantPart_scalarEnd, hc, constantPart_one_tmul] at h
  exact h

theorem act_eq_of_op_eq {P Q : Module.End k (M.HochschildTotal Finset.univ)}
    (hP : Commute (M.hochschildDifferential Finset.univ) P)
    (hQ : Commute (M.hochschildDifferential Finset.univ) Q) (h : P = Q) :
    OperatorHomology.act P hP = OperatorHomology.act Q hQ :=
  OperatorHomology.map_eq_of_eq _ _ h

/-- The triply graded homology of the model of a positive stabilisation is that of the complex,
with the tridegree shifted by `(1, 0, -1)`; the new strand acts as the last of the old ones. -/
theorem exists_totalEquiv_posModel (M : BimoduleComplex k (m + 1)) :
    ∃ e : M.posModel.TotalHomology ≃ₗ[k] M.TotalHomology,
      (∀ a j b : ℤ, (M.posModel.totalPiece a j b).map e.toLinearMap =
        M.totalPiece (a + 1) (j + 0) (b + -1)) ∧
      ∀ i, e.toLinearMap ∘ₗ M.posModel.totalX i =
          M.totalX ((Fin.lastCases (Fin.last m) id : Fin (m + 1 + 1) → Fin (m + 1)) i) ∘ₗ
            e.toLinearMap ∧
        e.toLinearMap ∘ₗ M.posModel.totalTheta i =
          M.totalTheta ((Fin.lastCases (Fin.last m) id : Fin (m + 1 + 1) → Fin (m + 1)) i) ∘ₗ
            e.toLinearMap := by
  obtain ⟨e, hp, hn⟩ := exists_classEquiv 1 0 (-1)
    (E := -M.hochschildDifferential Finset.univ) M.posRetract M.posSection
    (by rw [LinearMap.neg_comp, posRetract_comp_differential])
    (by rw [LinearMap.comp_neg, differential_comp_posSection])
    M.posHomotopy M.posSection_comp_posRetract_sub 0
    (by rw [posRetract_comp_posSection, sub_self, LinearMap.comp_zero, LinearMap.zero_comp,
      add_zero])
    (fun _ _ _ _ => M.posRetract_mem) (fun _ _ _ _ => M.posSection_mem)
  let ν := OperatorHomology.negEquiv (M.hochschildDifferential Finset.univ)
  have hν : ∀ a j b, (classPiece (-M.hochschildDifferential Finset.univ) a j b).map ν.toLinearMap =
      M.totalPiece a j b := fun a j b => le_antisymm
    (by
      rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨⟨t.1, le_of_eq (LinearMap.ker_neg _) t.2⟩, ht, rfl⟩)
    (by
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨Submodule.Quotient.mk ⟨t.1, le_of_eq (LinearMap.ker_neg _).symm t.2⟩,
        ⟨_, ht, rfl⟩, rfl⟩)
  have key : ∀ (P : Module.End k (M.posModel.HochschildTotal Finset.univ))
      (Q : Module.End k (M.HochschildTotal Finset.univ)), M.posRetract ∘ₗ P = Q ∘ₗ M.posRetract →
      ∀ (hP : Commute (M.posModel.hochschildDifferential Finset.univ) P)
        (hQ : Commute (M.hochschildDifferential Finset.univ) Q),
        (e.trans ν).toLinearMap ∘ₗ OperatorHomology.act P hP =
          OperatorHomology.act Q hQ ∘ₗ (e.trans ν).toLinearMap := fun P Q h hP hQ => by
    rw [LinearEquiv.coe_trans, LinearMap.comp_assoc, hn P Q h hP hQ.neg_left,
      ← LinearMap.comp_assoc, OperatorHomology.negEquiv_comp_act _ _ hQ.neg_left hQ,
      LinearMap.comp_assoc]
  refine ⟨e.trans ν, fun a j b => ?_, fun i => ⟨key _ _ ?_ _ _, key _ _ ?_ _ _⟩⟩
  · rw [LinearEquiv.coe_trans, Submodule.map_comp, hp, hν]
  · induction i using Fin.lastCases with
    | last => simpa using M.posRetract_comp_hochschildX_last
    | cast q => simpa using M.posRetract_comp_hochschildX_castSucc q
  · induction i using Fin.lastCases with
    | last => simpa using M.posRetract_comp_hochschildWedge_last
    | cast q => simpa using M.posRetract_comp_hochschildWedge_castSucc q

/-- The triply graded homology of the model of a negative stabilisation is that of the complex,
with the tridegree shifted by `(3, -1, 0)`; the new strand acts as the last of the old ones. -/
theorem exists_totalEquiv_negModel (M : BimoduleComplex k (m + 1)) :
    ∃ e : M.negModel.TotalHomology ≃ₗ[k] M.TotalHomology,
      (∀ a j b : ℤ, (M.negModel.totalPiece a j b).map e.toLinearMap =
        M.totalPiece (a + 3) (j + -1) (b + 0)) ∧
      ∀ i, e.toLinearMap ∘ₗ M.negModel.totalX i =
          M.totalX ((Fin.lastCases (Fin.last m) id : Fin (m + 1 + 1) → Fin (m + 1)) i) ∘ₗ
            e.toLinearMap ∧
        e.toLinearMap ∘ₗ M.negModel.totalTheta i =
          M.totalTheta ((Fin.lastCases (Fin.last m) id : Fin (m + 1 + 1) → Fin (m + 1)) i) ∘ₗ
            e.toLinearMap := by
  obtain ⟨e, hp, hn⟩ := exists_classEquiv 3 (-1) 0 M.negRetract M.negSection
    M.negRetract_comp_differential.symm M.differential_comp_negSection
    M.negHomotopy M.negSection_comp_negRetract_sub 0
    (by rw [negRetract_comp_negSection, sub_self, LinearMap.comp_zero, LinearMap.zero_comp,
      add_zero])
    (fun _ _ _ _ => M.negRetract_mem) (fun _ _ _ _ => M.negSection_mem)
  refine ⟨e, hp, fun i => ⟨hn _ _ ?_ _ _, hn _ _ ?_ _ _⟩⟩
  · induction i using Fin.lastCases with
    | last => simpa using M.negRetract_comp_hochschildX_last
    | cast q => simpa using M.negRetract_comp_hochschildX_castSucc q
  · induction i using Fin.lastCases with
    | last => simpa using M.negRetract_comp_hochschildWedge_last
    | cast q => simpa using M.negRetract_comp_hochschildWedge_castSucc q

section Swap

variable (hM : M.RightFree) (hN : N.RightFree)

/-- The exchange of the factors on the Hochschild cohomology of a tensor product. -/
def tensorSwap :
    (M.tensor N).HochschildTotal Finset.univ →ₗ[k] (N.tensor M).HochschildTotal Finset.univ :=
  (boxHochschildEquiv M hN).toLinearMap ∘ₗ swapHochschild M N ∘ₗ
    (boxHochschildEquiv N hM).symm.toLinearMap

theorem tensorSwap_boxHochschildEquiv (w : (boxtimes M N).HochschildTotal Finset.univ) :
    tensorSwap hM hN (boxHochschildEquiv N hM w) =
      boxHochschildEquiv M hN (swapHochschild M N w) := by
  simp [tensorSwap]

theorem tensorSwap_comp_tensorSwap : tensorSwap hN hM ∘ₗ tensorSwap hM hN = LinearMap.id := by
  refine LinearMap.ext fun z => ?_
  obtain ⟨w, rfl⟩ := (boxHochschildEquiv N hM).surjective z
  rw [LinearMap.comp_apply, tensorSwap_boxHochschildEquiv, tensorSwap_boxHochschildEquiv]
  exact congrArg _ (LinearMap.congr_fun (swapHochschild_comp_swapHochschild M N) w)

theorem tensorSwap_mem {a j b : ℤ} {z : (M.tensor N).HochschildTotal Finset.univ}
    (hz : z ∈ (M.tensor N).hochschildPiece Finset.univ a j b) :
    tensorSwap hM hN z ∈ (N.tensor M).hochschildPiece Finset.univ a j b := by
  rw [← sub_add_cancel a (2 * (n : ℤ))] at hz ⊢
  rw [← map_hochschildPiece_boxHochschildEquiv hM] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  rw [← map_hochschildPiece_boxHochschildEquiv hN]
  exact ⟨_, swapHochschild_mem_hochschildPiece M N hw, (tensorSwap_boxHochschildEquiv hM hN w).symm⟩

/-- Operators that correspond on both sides of the exchange. -/
theorem tensorSwap_comp {A : Module.End k ((boxtimes M N).HochschildTotal Finset.univ)}
    {P : Module.End k ((M.tensor N).HochschildTotal Finset.univ)}
    {B : Module.End k ((boxtimes N M).HochschildTotal Finset.univ)}
    {Q : Module.End k ((N.tensor M).HochschildTotal Finset.univ)}
    (h₁ : (boxHochschildEquiv N hM).toLinearMap ∘ₗ A = P ∘ₗ (boxHochschildEquiv N hM).toLinearMap)
    (h₂ : swapHochschild M N ∘ₗ A = B ∘ₗ swapHochschild M N)
    (h₃ : (boxHochschildEquiv M hN).toLinearMap ∘ₗ B =
      Q ∘ₗ (boxHochschildEquiv M hN).toLinearMap) :
    tensorSwap hM hN ∘ₗ P = Q ∘ₗ tensorSwap hM hN := by
  refine LinearMap.ext fun z => ?_
  obtain ⟨w, rfl⟩ := (boxHochschildEquiv N hM).surjective z
  have e₁ := LinearMap.congr_fun h₁ w
  have e₂ := LinearMap.congr_fun h₂ w
  have e₃ := LinearMap.congr_fun h₃ (swapHochschild M N w)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at e₁ e₂ e₃
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← e₁, tensorSwap_boxHochschildEquiv,
    tensorSwap_boxHochschildEquiv, e₂, e₃]

theorem boxHochschildEquiv_differential :
    (boxHochschildEquiv N hM).toLinearMap ∘ₗ (boxtimes M N).hochschildDifferential Finset.univ =
      (M.tensor N).hochschildDifferential Finset.univ ∘ₗ
        (boxHochschildEquiv N hM).toLinearMap :=
  boxHochschildEquiv_hochschildEnd hM
    ⟨(boxtimes M N).d, TwistedAction.d_mem_biCentralizer (boxtimes M N)⟩
    ⟨(M.tensor N).d, TwistedAction.d_mem_biCentralizer (M.tensor N)⟩ fun _ => rfl

theorem tensorSwap_differential :
    (N.tensor M).hochschildDifferential Finset.univ ∘ₗ tensorSwap hM hN =
      tensorSwap hM hN ∘ₗ (M.tensor N).hochschildDifferential Finset.univ :=
  (tensorSwap_comp hM hN (boxHochschildEquiv_differential hM)
    (swapHochschild_hochschildEnd M N
      (g := ⟨(boxtimes M N).d, TwistedAction.d_mem_biCentralizer (boxtimes M N)⟩)
      (g' := ⟨(boxtimes N M).d, TwistedAction.d_mem_biCentralizer (boxtimes N M)⟩)
      fun v => (LinearMap.congr_fun (signedSwap_comp_tensorD M N) v).symm)
    (boxHochschildEquiv_differential hN)).symm

end Swap

end BimoduleComplex

namespace TwistedAction

open BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} {M N : BimoduleComplex k n} {σ τ : Equiv.Perm (Fin n)}

/-- The variables of a strand and of the next one along the permutation act alike. -/
theorem totalX_apply_perm (T : TwistedAction M σ) (i : Fin n) :
    M.totalX (σ i) = M.totalX i := by
  have hr := hochschildX_eq_hochschildEnd_xr M (σ i)
  have hb : Commute (M.hochschildDifferential Finset.univ)
      (M.hochschildEnd Finset.univ ⟨M.xr (σ i), xr_mem_biCentralizer M (σ i)⟩) :=
    hr ▸ (commute_X_hochschildD M Finset.univ (σ i)).symm
  refine (act_eq_of_op_eq _ hb hr).trans (act_hochschildEnd_eq
    (a := ⟨M.xl i, xl_mem_biCentralizer M i⟩) (b := ⟨M.xr (σ i), xr_mem_biCentralizer M (σ i)⟩)
    (h := ⟨T.ξ i, T.xi_mem_biCentralizer i⟩) (T.isTwistedAction.d_ξ i).symm
    (commute_X_hochschildD M Finset.univ i).symm hb).symm

/-- A translation at the strand `i` shows that the exterior generators of `i` and `σ i` act
alike. -/
theorem totalTheta_eq_of_translation (T : TwistedAction M σ) (i : Fin n) (Δ : T.Translation i) :
    M.totalTheta i = M.totalTheta (σ i) := by
  classical
  obtain ⟨H, hH⟩ := M.exists_wedge_nullHomotopy
    (fun l => (if i = l then 1 else 0) - if σ i = l then 1 else 0) Δ.Δ Δ.η
    (fun l m => by
      simp only [theta, mul_sub, sub_mul, (Δ.commute_xr_η _ _).eq]
      linear_combination (norm := abel) Δ.xl_η_symm l m)
    fun l => by
      simp only [theta, mul_sub, sub_mul, sub_smul, ite_smul, one_smul, zero_smul]
      linear_combination (norm := abel) Δ.Δ_xl l - Δ.Δ_xr l
  refine OperatorHomology.act_eq_of_homotopy _ _ H H (Eq.trans ?_ hH)
  simp only [sub_smul, ite_smul, one_smul, zero_smul, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

/-- A translation at the strand `i` of the first factor shows that on `boxtimes M N` the exterior
generators of the slot `i` of the first block and of the slot `σ i` of the second are opposite up
to a null homotopy. -/
theorem exists_boxWedge_nullHomotopy (T : TwistedAction M σ) (N : BimoduleComplex k n) (i : Fin n)
    (Δ : T.Translation i) : ∃ H : Module.End k ((boxtimes M N).HochschildTotal Finset.univ),
      (boxtimes M N).hochschildWedge Finset.univ (Fin.castAdd n i) +
          (boxtimes M N).hochschildWedge Finset.univ (Fin.natAdd n (σ i)) =
        (boxtimes M N).hochschildDifferential Finset.univ * H +
          H * (boxtimes M N).hochschildDifferential Finset.univ := by
  classical
  let L : Module.End k M.carrier →ₐ[k] Module.End k (boxtimes M N).carrier :=
    Module.End.rTensorAlgHom k M.carrier N.carrier
  let R : Module.End k N.carrier →ₐ[k] Module.End k (boxtimes M N).carrier :=
    Module.End.lTensorAlgHom k N.carrier M.carrier
  have hLR : ∀ f g, Commute (L f) (R g) := fun f g => TensorProduct.ext' fun _ _ => rfl
  have hbr : ∀ f a g, L f * (L a - R g) - (L a - R g) * L f = L (f * a - a * f) := fun f a g => by
    rw [mul_sub, sub_mul, (hLR f g).eq, sub_sub_sub_cancel_right, map_sub, map_mul, map_mul]
  have hcast : ∀ q, (boxtimes M N).theta (Fin.castAdd n q) = L (M.xl q) - R (N.xr q) := fun q =>
    (boxtimes_theta_castAdd M N q).trans rfl
  have hnat : ∀ q, (boxtimes M N).theta (Fin.natAdd n q) = L (M.xr q) - R (N.xl q) := fun q =>
    (boxtimes_theta_natAdd M N q).trans rfl
  let η : Fin (n + n) → Module.End k (boxtimes M N).carrier :=
    Fin.addCases (fun l => L (Δ.η l)) 0
  let c : Fin (n + n) → k :=
    Fin.addCases (fun l => if i = l then 1 else 0) fun l => if σ i = l then 1 else 0
  obtain ⟨H, hH⟩ := (boxtimes M N).exists_wedge_nullHomotopy c (L Δ.Δ) η (fun l m => by
      refine Fin.addCases (fun l => ?_) (fun l => ?_) l <;>
        refine Fin.addCases (fun m => ?_) (fun m => ?_) m <;>
        simp only [η, Fin.addCases_left, Fin.addCases_right, Pi.zero_apply, zero_mul, mul_zero,
          hcast, hnat, hbr, (Δ.commute_xr_η _ _).eq, sub_self, map_zero]
      refine congrArg L ?_
      linear_combination (norm := abel) Δ.xl_η_symm l m) fun l => by
    have hd : ((boxtimes M N).d : Module.End k (boxtimes M N).carrier) =
        L M.d + L M.sign * R N.d := TensorProduct.ext' fun _ _ => rfl
    refine Fin.addCases (fun l => ?_) (fun l => ?_) l
    · rw [hcast, hbr, hd, show η (Fin.castAdd n l) = L (Δ.η l) from Fin.addCases_left _,
        show c (Fin.castAdd n l) = if i = l then 1 else 0 from Fin.addCases_left _, Δ.Δ_xl,
        add_mul, mul_add, mul_assoc (L M.sign), ← (hLR (Δ.η l) N.d).eq, ← mul_assoc, ← mul_assoc,
        ← map_mul, ← map_mul, ← map_mul, ← map_mul,
        (Δ.hasBidegree_η l).sign_anticomm odd_neg_one, map_neg, neg_mul, map_add, map_add,
        ite_smul, one_smul, zero_smul, apply_ite L, map_one, map_zero]
      abel
    · rw [hnat, hbr, show η (Fin.natAdd n l) = 0 from Fin.addCases_right _,
        show c (Fin.natAdd n l) = if σ i = l then 1 else 0 from Fin.addCases_right _, Δ.Δ_xr,
        mul_zero, zero_mul, add_zero, add_zero, ite_smul, one_smul, zero_smul, apply_ite L,
        map_one, map_zero]
  refine ⟨H, Eq.trans ?_ hH⟩
  rw [Fin.sum_univ_add]
  simp only [c, Fin.addCases_left, Fin.addCases_right, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- The middle variable of the slot `σ i` acts as the left variable of the slot `i`. -/
theorem act_middle_eq_totalX (S : TwistedAction M σ) (N : BimoduleComplex k n) (i : Fin n)
    (h : Commute ((M.tensor N).hochschildDifferential Finset.univ)
      ((M.tensor N).hochschildEnd Finset.univ (middle M N (σ i)))) :
    OperatorHomology.act _ h = (M.tensor N).totalX i := by
  refine (act_hochschildEnd_eq (a := ⟨(M.tensor N).xl i, xl_mem_biCentralizer (M.tensor N) i⟩)
    (h := ⟨_, tensorLeftEnd_mem_biCentralizer (N := N) ⟨S.ξ i, S.xi_mem_biCentralizer i⟩⟩)
    (tensor_ext M N fun m m' => ?_) _ h).symm
  have hd : M.d (S.ξ i m) + S.ξ i (M.d m) = M.xl i m - M.xr (σ i) m :=
    LinearMap.congr_fun (S.isTwistedAction.d_ξ i) m
  have hs : M.sign (S.ξ i m) = -(S.ξ i (M.sign m)) :=
    LinearMap.congr_fun ((S.hasBidegree_ξ i).sign_anticomm (by decide)) m
  change tmul M N (M.xl i m) m' - tmul M N (M.xr (σ i) m) m' =
    (M.tensor N).d (tmul M N (S.ξ i m) m') +
      tensorLeftEnd M N ⟨S.ξ i, _⟩ ((M.tensor N).d (tmul M N m m'))
  rw [tensor_d_tmul, tensor_d_tmul, map_add, hs, ← BimoduleComplex.sub_tmul, ← hd,
    BimoduleComplex.add_tmul, BimoduleComplex.neg_tmul]
  change _ = _ + (tmul M N (S.ξ i (M.d m)) m' + tmul M N (S.ξ i (M.sign m)) (N.d m'))
  abel

/-- The exchange of the factors of a tensor product gives an isomorphism of triply graded
homologies that matches the variables and exterior generators. -/
theorem exists_totalEquiv_tensorComm (T' : TwistedAction N τ) (hM : M.RightFree)
    (hN : N.RightFree) (hΔ : ∀ i, Nonempty (T'.Translation i)) :
    ∃ e : (M.tensor N).TotalHomology ≃ₗ[k] (N.tensor M).TotalHomology,
      (∀ a j b : ℤ, ((M.tensor N).totalPiece a j b).map e.toLinearMap =
        (N.tensor M).totalPiece a j b) ∧
      ∀ i, e.toLinearMap ∘ₗ (M.tensor N).totalX i =
          (N.tensor M).totalX (τ.symm i) ∘ₗ e.toLinearMap ∧
        e.toLinearMap ∘ₗ (M.tensor N).totalTheta i =
          (N.tensor M).totalTheta (τ.symm i) ∘ₗ e.toLinearMap := by
  obtain ⟨e, hp, hn⟩ := exists_classEquiv 0 0 0 (tensorSwap hM hN) (tensorSwap hN hM)
    (tensorSwap_differential hM hN) (tensorSwap_differential hN hM)
    0 (by rw [tensorSwap_comp_tensorSwap]; simp) 0 (by rw [tensorSwap_comp_tensorSwap]; simp)
    (fun a j b z hz => by simpa only [add_zero] using tensorSwap_mem hM hN hz)
    (fun a j b z hz => by simpa only [neg_zero, add_zero] using tensorSwap_mem hN hM hz)
  have hcomm : ∀ {P : Module.End k ((M.tensor N).HochschildTotal Finset.univ)}
      {Q : Module.End k ((N.tensor M).HochschildTotal Finset.univ)},
      tensorSwap hM hN ∘ₗ P = Q ∘ₗ tensorSwap hM hN →
      Commute ((M.tensor N).hochschildDifferential Finset.univ) P →
        Commute ((N.tensor M).hochschildDifferential Finset.univ) Q := fun {P Q} h hP => by
    have hd := tensorSwap_differential hM hN
    refine LinearMap.ext fun z => ?_
    obtain ⟨w, rfl⟩ : ∃ w, tensorSwap hM hN w = z :=
      ⟨_, LinearMap.congr_fun (tensorSwap_comp_tensorSwap hN hM) z⟩
    have h₁ := LinearMap.congr_fun h w
    have h₂ := LinearMap.congr_fun hd (P w)
    have h₃ := LinearMap.congr_fun hP.eq w
    have h₄ := LinearMap.congr_fun h ((M.tensor N).hochschildDifferential Finset.univ w)
    have h₅ := LinearMap.congr_fun hd w
    simp only [LinearMap.comp_apply, Module.End.mul_apply] at h₁ h₂ h₃ h₄ h₅ ⊢
    rw [← h₁, h₂, h₃, h₄, h₅]
  refine ⟨e, fun a j b => by simpa only [add_zero] using hp a j b, fun i => ⟨?_, ?_⟩⟩
  · let g : (boxtimes M N).biCentralizer :=
      ⟨_, xl_mem_biCentralizer (boxtimes M N) (Fin.castAdd n i)⟩
    let g' : (boxtimes N M).biCentralizer :=
      ⟨_, xr_mem_biCentralizer (boxtimes N M) (Fin.natAdd n i)⟩
    have hbox : ∀ v, ((boxtimes M N).xl (Fin.castAdd n i)) v =
        TensorProduct.map (M.xl i) LinearMap.id v := fun v =>
      LinearMap.congr_fun (Fin.addCases_left
        (motive := fun _ => Module.End k (TensorProduct k M.carrier N.carrier))
        (left := fun q => TensorProduct.map (M.xl q) LinearMap.id)
        (right := fun q => TensorProduct.map (M.xr q) LinearMap.id) i) v
    have hbox' : ∀ v, ((boxtimes N M).xr (Fin.natAdd n i)) v =
        TensorProduct.map LinearMap.id (M.xl i) v := fun v =>
      LinearMap.congr_fun (Fin.addCases_right
        (motive := fun _ => Module.End k (TensorProduct k N.carrier M.carrier))
        (left := fun q => TensorProduct.map LinearMap.id (M.xr q))
        (right := fun q => TensorProduct.map LinearMap.id (M.xl q)) i) v
    have h := tensorSwap_comp hM hN
      (boxHochschildEquiv_hochschildEnd hM g ⟨_, xl_mem_biCentralizer (M.tensor N) i⟩ fun v => by
        refine Eq.trans ?_ (congrArg (boxQuot M N) (hbox v).symm)
        exact LinearMap.congr_fun (f := (M.tensor N).xl i ∘ₗ boxQuot M N)
          (g := boxQuot M N ∘ₗ TensorProduct.map (M.xl i) LinearMap.id)
          (TensorProduct.ext' fun m m' => rfl) v)
      (swapHochschild_hochschildEnd M N (g := g) (g' := g') fun v => by
        refine LinearMap.congr_fun (f := g'.1 ∘ₗ (signedSwap M N).toLinearMap)
          (g := (signedSwap M N).toLinearMap ∘ₗ g.1)
          (tensor_ext_of_piece M N fun a b a' b' m m' hm hm' => ?_) v
        change (boxtimes N M).xr (Fin.natAdd n i) (signedSwap M N (m ⊗ₜ[k] m')) =
          signedSwap M N ((boxtimes M N).xl (Fin.castAdd n i) (m ⊗ₜ[k] m'))
        refine (hbox' _).trans (Eq.trans ?_ (congrArg (signedSwap M N) (hbox _).symm))
        rw [signedSwap_tmul M N hm hm', map_smul, TensorProduct.map_tmul, TensorProduct.map_tmul,
          LinearMap.id_apply, signedSwap_tmul M N (M.xl_mem i a b m hm) hm'])
      (boxHochschildEquiv_hochschildEnd hN g' (middle N M i) fun v => by
        refine Eq.trans ?_ (congrArg (boxQuot N M) (hbox' v).symm)
        exact LinearMap.congr_fun (f := (middle N M i).1 ∘ₗ boxQuot N M)
          (g := boxQuot N M ∘ₗ TensorProduct.map LinearMap.id (M.xl i))
          (TensorProduct.ext' fun m' m => xr_tmul N M i m' m) v)
    have hc := hcomm h (commute_X_hochschildD (M.tensor N) Finset.univ i).symm
    refine (hn _ _ h _ hc).trans (congrArg (· ∘ₗ e.toLinearMap) ?_)
    have hm := act_middle_eq_totalX T' M (τ.symm i)
    simp only [Equiv.apply_symm_apply] at hm
    exact hm hc
  · let ε := boxHochschildEquiv M hN
    obtain ⟨Δ⟩ := hΔ (τ.symm i)
    obtain ⟨H, hH⟩ := T'.exists_boxWedge_nullHomotopy M (τ.symm i) Δ
    rw [Equiv.apply_symm_apply] at hH
    let Q : Module.End k ((N.tensor M).HochschildTotal Finset.univ) := ε.toLinearMap ∘ₗ
      (-(boxtimes N M).hochschildWedge Finset.univ (Fin.natAdd n i)) ∘ₗ ε.symm.toLinearMap
    have hs := swapHochschild_hochschildWedge M N (Fin.natAdd n i)
    rw [finAddFlip_apply_natAdd, ← LinearMap.neg_comp] at hs
    have h : tensorSwap hM hN ∘ₗ (M.tensor N).hochschildWedge Finset.univ i =
        Q ∘ₗ tensorSwap hM hN :=
      tensorSwap_comp hM hN (boxHochschildEquiv_hochschildWedge hM i) hs
        (LinearMap.ext fun w => by simp [Q, ε])
    have hc := hcomm h ((M.tensor N).commute_hochschildDifferential_wedge i)
    refine (hn _ _ h _ hc).trans (congrArg (· ∘ₗ e.toLinearMap) ?_)
    let K : Module.End k ((N.tensor M).HochschildTotal Finset.univ) :=
      -(ε.toLinearMap ∘ₗ H ∘ₗ ε.symm.toLinearMap)
    refine OperatorHomology.act_eq_of_homotopy _ _ K K (LinearMap.ext fun z => ?_)
    obtain ⟨w, rfl⟩ := ε.surjective z
    have h₁ := LinearMap.congr_fun hH w
    have h₂ := LinearMap.congr_fun (boxHochschildEquiv_hochschildWedge (N := M) hN (τ.symm i)) w
    have h₃ := LinearMap.congr_fun (boxHochschildEquiv_differential (N := M) hN) w
    have h₄ := LinearMap.congr_fun (boxHochschildEquiv_differential (N := M) hN) (H w)
    simp only [LinearMap.comp_apply, LinearMap.add_apply, Module.End.mul_apply,
      LinearEquiv.coe_coe] at h₁ h₂ h₃ h₄
    simp only [Q, K, ε, LinearMap.sub_apply, LinearMap.add_apply, Module.End.mul_apply,
      LinearMap.neg_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, map_neg,
      LinearEquiv.symm_apply_apply]
    rw [← h₂, ← h₃, ← h₄, LinearEquiv.symm_apply_apply, ← neg_add, ← map_add, ← h₁, map_add]
    abel

end TwistedAction

end Soergel
