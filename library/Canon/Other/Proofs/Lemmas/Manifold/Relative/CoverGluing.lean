import Canon.Other.Proofs.Lemmas.Manifold.Relative.GluingExistence
import Canon.Other.Proofs.Lemmas.Manifold.Relative.CohomologyAbsolute

/-!
# Relative first classes of an open cover glue

A space is covered by two open pieces. A relative class of the first piece and a homomorphism on
the first homology of the second that agree on the first homology of their intersection come from
one class of the space relative to a totally disconnected set.

## Main results

* `Canon.RelativeCohomologyOne.exists_of_open_cover`
-/

noncomputable section

open Set Function Topology

namespace Canon.RelativeCohomologyOne

variable {P Q R X : Type} [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace R]
  [TopologicalSpace X] {A : Type} [AddCommGroup A] {sP : Set P} {s : Set X}

/-- A relative class of one piece and a homomorphism on the first homology of the other, equal on
their intersection, come from a class of the space. -/
theorem exists_of_open_cover (a : C(P, X)) (b : C(Q, X)) (ha : IsOpenEmbedding a)
    (hb : IsOpenEmbedding b) (hab : range a ∪ range b = univ) (i : C(R, P)) (k : C(R, Q))
    (hik : ∀ r, a (i r) = b (k r)) (hk : IsEmbedding k)
    (hseam : range a ∩ range b ⊆ range fun r ↦ a (i r)) (hsa : MapsTo a sP s)
    (hs : IsTotallyDisconnected s)
    (cP : RelativeCohomologyOne P A sP) (θ : singularHomology 1 Q →+ A)
    (h : (toHomologyHom cP).comp (singularHomologyMap 1 i) = θ.comp (singularHomologyMap 1 k)) :
    ∃ c : RelativeCohomologyOne X A s, map a hsa c = cP ∧
      (toHomologyHom c).comp (singularHomologyMap 1 b) = θ := by
  classical
  obtain ⟨cQ, hcQ⟩ := bijective_toHomologyHom_empty.2 θ
  obtain ⟨fQ, fP, hQ, hP, hfR⟩ := exists_eq_on_seam (sP := (∅ : Set Q)) (sQ := sP)
    (sR := (∅ : Set R)) k hk.injective i (mapsTo_empty _ _) (mapsTo_empty _ _) (fun _ hr ↦ hr)
    (cP := cQ) (cQ := cP) <| bijective_toHomologyHom_empty.1 <| AddMonoidHom.ext fun z ↦ by
      rw [toHomologyHom_map, toHomologyHom_map, hcQ]
      exact (DFunLike.congr_fun h z).symm
  let liftA : ∀ {n : ℕ} (ξ : SingularSimplex X n), range ξ ⊆ range a → SingularSimplex P n :=
    fun ξ hξ ↦ ⟨fun w ↦ ha.isEmbedding.toHomeomorph.symm ⟨ξ w, hξ ⟨w, rfl⟩⟩,
      ha.isEmbedding.toHomeomorph.symm.continuous.comp (ξ.continuous.subtype_mk _)⟩
  let liftB : ∀ {n : ℕ} (ξ : SingularSimplex X n), range ξ ⊆ range b → SingularSimplex Q n :=
    fun ξ hξ ↦ ⟨fun w ↦ hb.isEmbedding.toHomeomorph.symm ⟨ξ w, hξ ⟨w, rfl⟩⟩,
      hb.isEmbedding.toHomeomorph.symm.continuous.comp (ξ.continuous.subtype_mk _)⟩
  have hA : ∀ {n} (ξ : SingularSimplex X n) hξ, a.comp (liftA ξ hξ) = ξ := fun ξ hξ ↦
    ContinuousMap.ext fun w ↦
      congrArg Subtype.val (ha.isEmbedding.toHomeomorph.apply_symm_apply ⟨ξ w, hξ ⟨w, rfl⟩⟩)
  have hB : ∀ {n} (ξ : SingularSimplex X n) hξ, b.comp (liftB ξ hξ) = ξ := fun ξ hξ ↦
    ContinuousMap.ext fun w ↦
      congrArg Subtype.val (hb.isEmbedding.toHomeomorph.apply_symm_apply ⟨ξ w, hξ ⟨w, rfl⟩⟩)
  have key : ∀ ξ : SingularSimplex X 1, ∀ (hξa : range ξ ⊆ range a) (hξb : range ξ ⊆ range b),
      fP.1 (liftA ξ hξa) = fQ.1 (liftB ξ hξb) := by
    intro ξ hξa hξb
    have hkr : ∀ w, liftB ξ hξb w ∈ range k := fun w ↦ by
      obtain ⟨r, hr⟩ := hseam ⟨hξa ⟨w, rfl⟩, hξb ⟨w, rfl⟩⟩
      exact ⟨r, hb.injective (((hik r).symm.trans hr).trans
        (congrFun (congrArg DFunLike.coe (hB ξ hξb)) w).symm)⟩
    let ρ : SingularSimplex R 1 := ⟨fun w ↦ hk.toHomeomorph.symm ⟨_, hkr w⟩,
      hk.toHomeomorph.symm.continuous.comp ((liftB ξ hξb).continuous.subtype_mk _)⟩
    have hρ : k.comp ρ = liftB ξ hξb := ContinuousMap.ext fun w ↦
      congrArg Subtype.val (hk.toHomeomorph.apply_symm_apply ⟨_, hkr w⟩)
    have hρ' : i.comp ρ = liftA ξ hξa := ContinuousMap.ext fun w ↦ ha.injective <| by
      show a (i (ρ w)) = a (liftA ξ hξa w)
      rw [hik, show k (ρ w) = liftB ξ hξb w from congrFun (congrArg DFunLike.coe hρ) w]
      exact (congrFun (congrArg DFunLike.coe (hB ξ hξb)) w).trans
        (congrFun (congrArg DFunLike.coe (hA ξ hξa)) w).symm
    rw [← hρ, ← hρ']
    exact (hfR ρ).symm
  let V : Bool → Set X := fun c ↦ cond c (range a) (range b)
  have hVo : ∀ c, IsOpen (V c) := fun c ↦ by
    cases c
    exacts [hb.isOpen_range, ha.isOpen_range]
  have hVc : ∀ x, ∃ c, x ∈ V c := fun x ↦ (hab.ge (mem_univ x)).elim
    (fun hx ↦ ⟨true, hx⟩) fun hx ↦ ⟨false, hx⟩
  let f : SingularSimplex X 1 → A := fun ξ ↦ if hξ : range ξ ⊆ range a then fP.1 (liftA ξ hξ) else
    if hξb : range ξ ⊆ range b then fQ.1 (liftB ξ hξb) else 0
  have hfb : ∀ (ξ : SingularSimplex X 1) (hξb : range ξ ⊆ range b),
      f ξ = fQ.1 (liftB ξ hξb) := fun ξ hξb ↦ by
    simp only [f]
    split_ifs with hξa
    exacts [key ξ hξa hξb, rfl]
  have hf : ∀ ξ : SingularSimplex X 2, (∃ c, range ξ ⊆ V c) →
      singularCoboundary X A 1 f ξ = 0 := by
    rintro ξ ⟨(_ | _), hξ⟩
    · have hj : ∀ j, range (ξ.face j) ⊆ range b := fun j ↦
        range_subset_iff.2 fun w ↦ hξ ⟨_, rfl⟩
      show ∑ j : Fin 3, (-1 : ℤ) ^ (j : ℕ) • f (ξ.face j) = 0
      simp only [hfb _ (hj _)]
      exact congrFun fQ.2.2 (liftB ξ hξ)
    · have hj : ∀ j, range (ξ.face j) ⊆ range a := fun j ↦
        range_subset_iff.2 fun w ↦ hξ ⟨_, rfl⟩
      show ∑ j : Fin 3, (-1 : ℤ) ^ (j : ℕ) • f (ξ.face j) = 0
      simp only [f, dif_pos (hj _)]
      exact congrFun fP.2.2 (liftA ξ hξ)
  obtain ⟨F, hF, hFf⟩ := exists_cocycle_eq_on_small hVo hVc f hf
  have hFs : F ∈ relativeCochains X A s 1 := fun ξ hξ ↦ by
    have hsub := hs (range ξ) hξ (isPreconnected_range ξ.continuous)
    rw [show ξ = ContinuousMap.const _ (ξ (stdSimplex.vertex 0)) from
      ContinuousMap.ext fun w ↦ hsub ⟨w, rfl⟩ ⟨_, rfl⟩]
    exact apply_const_eq_zero hF _
  refine ⟨mk ⟨F, hFs, hF⟩, ?_, ?_⟩
  · rw [map_mk, ← hP]
    refine congrArg mk (Subtype.ext (funext fun ξ ↦ ?_))
    have hξ : range (a.comp ξ) ⊆ range a := range_subset_iff.2 fun w ↦ ⟨_, rfl⟩
    show F (a.comp ξ) = fP.1 ξ
    rw [hFf _ ⟨true, hξ⟩]
    simp only [f, dif_pos hξ]
    exact congrArg fP.1 (ContinuousMap.ext fun w ↦ ha.injective
      (congrFun (congrArg DFunLike.coe (hA _ hξ)) w))
  · rw [← hcQ, ← hQ]
    refine AddMonoidHom.ext fun z ↦ ?_
    obtain ⟨z, rfl⟩ := cycleClass_surjective z
    have hm : MapsTo b (∅ : Set Q) s := mapsTo_empty _ _
    rw [AddMonoidHom.comp_apply, ← toHomologyHom_map b hm, map_mk, toHomologyHom_cycleClass,
      toHomologyHom_cycleClass]
    refine congrArg (fun g ↦ evalChain g z.1) (funext fun ξ ↦ ?_)
    have hξ : range (b.comp ξ) ⊆ range b := range_subset_iff.2 fun w ↦ ⟨_, rfl⟩
    show F (b.comp ξ) = fQ.1 ξ
    rw [hFf _ ⟨false, hξ⟩, hfb _ hξ]
    exact congrArg fQ.1 (ContinuousMap.ext fun w ↦ hb.injective
      (congrFun (congrArg DFunLike.coe (hB _ hξ)) w))

end Canon.RelativeCohomologyOne

end
