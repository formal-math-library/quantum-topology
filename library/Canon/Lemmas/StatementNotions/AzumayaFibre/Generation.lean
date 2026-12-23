/-
Elements of the quantised character variety that generate it near a good representation.
-/
import Canon.Lemmas.Checks.CharacterVariety.ClosedOrbits
import Canon.Lemmas.StatementNotions.AzumayaFibre.Average
import Canon.Lemmas.StatementNotions.AzumayaFibre.FibreMap
import Canon.Lemmas.StatementNotions.QuantumReduction.Finite

/-!
# Generation near a good representation

Let the simple module of the moduli algebra over a good representation be projective over the small
quantum group.  If the values of some elements of the quantised character variety there span all
endomorphisms, then these elements generate it over the functions on the character variety, up to a
function that is `1` at the representation.

* `StatementNotions.AzumayaFibre.exists_forall_repAction_eq`: over the functions of the
  representations, by Nakayama's lemma.
* `StatementNotions.AzumayaFibre.exists_eq_sum`: over the invariant functions, by the Reynolds
  operator.
-/

open TensorProduct QuantumGroup ChainFactorization ChainFactorization.ClassicalCharacterVariety

noncomputable section

namespace StatementNotions.AzumayaFibre

open SmallHopf AffineGroup ShortProofs.GoodLocus QuantumReduction

/-- **A stable ideal without zero on a closed orbit** contains a function that is one there. -/
theorem exists_orbitMap_eq_one {k H A : Type*} [Field k] [IsAlgClosed k] [CommRing H]
    [HopfAlgebra k H] [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    {P : RightComodule k H A} (hP : P.IsAlgebraCoaction) {x : A →ₐ[k] k} (hx : IsClosedOrbit hP x)
    {J : Ideal A} (hJ : ∀ g : Points k H k, ∀ a ∈ J, hP.point g.hom a ∈ J) {s : A} (hs : s ∈ J)
    (hsx : x s = 1) : ∃ j ∈ J, orbitMap hP x j = 1 := by
  have htop : J ⊔ RingHom.ker (orbitMap hP x) = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨χ, hχ⟩ := Unicity.exists_algHom_ker_eq (k := k) m
    have hker : ∀ b ∈ m, χ b = 0 := fun b hb => RingHom.mem_ker.1 (hχ.symm ▸ hb)
    obtain ⟨g, hg⟩ := hx χ fun a ha => hker a (hle (Submodule.mem_sup_right ha))
    have h1 := hker _ (hle (Submodule.mem_sup_left (hJ g⁻¹ s hs)))
    rw [hg, AlgHom.comp_apply, ← AlgHom.comp_apply (hP.point _), ← point_mul, mul_inv_cancel,
      point_one, AlgHom.id_apply, hsx] at h1
    exact one_ne_zero h1
  obtain ⟨j, hj, v, hv, h1⟩ := Submodule.mem_sup.1 ((Ideal.eq_top_iff_one _).1 htop)
  exact ⟨j, hj, by rw [← map_one (orbitMap hP x), ← h1, map_add, RingHom.mem_ker.1 hv, add_zero]⟩

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} [hq : Fact (G.IsFrobeniusOrder q)]
  {g : ℕ} {Fr : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] moduliAlgebra D g}
  (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1) (hFr : IsFrobeniusMap D g Fr)
  {ρ : Representation (ClassicalFunctions G) g} {W : Type} [AddCommGroup W] [Module ℂ W]
  {π : moduliAlgebra D g →ₐ[ℂ] Module.End ℂ W} {φ : SmallHopf G q →ₐ[ℂ] Module.End ℂ W}
  (h : IsFibreRep Fr (ρ.eval.comp (RepRing.mk (ClassicalFunctions G) g)) π φ)
  {t : SmallHopf G q} (ht : Hopf.IsLeftIntegral ℂ t) {y₀ : Module.End ℂ W}
  (hy : innerAct φ t y₀ = 1)
  {θ : quantumCharacterVariety D g →ₐ[ℂ] Module.End ℂ (invariantVectors φ)}
  (hθ : ∀ (x : quantumCharacterVariety D g) (a : moduliAlgebra D g),
    x.1 = Submodule.Quotient.mk a → ∀ w, (θ x w : W) = π a w)

include hD h ht hy hθ in
/-- Near a good representation elements whose values span generate the invariants of the small
quantum group. -/
theorem exists_forall_repAction_eq (hZ : Fr.range ≤ Subalgebra.center ℂ (moduliAlgebra D g))
    {ι : Type} [Fintype ι] {c : ι → quantumCharacterVariety D g}
    (hc : Submodule.span ℂ (Set.range fun i => θ (c i)) = ⊤) :
    ∃ s : RepRing (ClassicalFunctions G) g, ρ.eval s = 1 ∧ ∀ r : quantumCharacterVariety D g,
      ∃ f : ι → RepRing (ClassicalFunctions G) g,
        repAction hD hFr hZ s r.1 = ∑ i, repAction hD hFr hZ (f i) (c i).1 := by
  let _ := Module.compHom (moduliAlgebra D g ⧸ momentIdeal D g) (repAction hD hFr hZ).toRingHom
  have := moduleFinite_quotient hD hFr hZ hq.1
  have := finiteType_classicalFunctions G
  have : Algebra.FiniteType ℂ (RepRing (ClassicalFunctions G) g) := finiteType_repRing
  have := Algebra.FiniteType.isNoetherianRing ℂ (RepRing (ClassicalFunctions G) g)
  let M : Submodule (RepRing (ClassicalFunctions G) g) (moduliAlgebra D g ⧸ momentIdeal D g) :=
    { carrier := {m | ∃ a, (∀ x, (smallAction D g).act x a - Coalgebra.counit (R := ℂ) x • a ∈
        momentIdeal D g) ∧ Submodule.Quotient.mk a = m}
      add_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        refine ⟨a + b, fun x => ?_, rfl⟩
        rw [map_add, smul_add, add_sub_add_comm]
        exact add_mem (ha x) (hb x)
      zero_mem' := ⟨0, fun x => by simp, rfl⟩
      smul_mem' := by
        rintro f _ ⟨a, ha, rfl⟩
        obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective f
        refine ⟨Fr f * a, fun x => ?_, rfl⟩
        have h1 := act_mul_sub_mul_mem ha (Fr f) x
        rwa [smallAction_map hFr, smul_mul_assoc] at h1 }
  let N := Submodule.span (RepRing (ClassicalFunctions G) g) (Set.range fun i => (c i).1)
  have hsmul (z : ℂ) (m : moduliAlgebra D g ⧸ momentIdeal D g) :
      algebraMap ℂ (RepRing (ClassicalFunctions G) g) z • m = z • m :=
    LinearMap.congr_fun (AlgHom.commutes (repAction hD hFr hZ) z) m
  have hM (r : quantumCharacterVariety D g) : r.1 ∈ M := by
    obtain ⟨a, hr⟩ := Submodule.Quotient.mk_surjective _ r.1
    exact ⟨a, smallAction_sub_mem (mk_mem_invariantsModulo_iff.1 (hr.symm ▸ r.2)), hr⟩
  have hspan {z : moduliAlgebra D g} (hz : z ∈ Ideal.span (Fr '' {f |
      (ρ.eval.comp (RepRing.mk (ClassicalFunctions G) g)) f = 0})) :
      Submodule.Quotient.mk ((smallAction D g).act t z) ∈ RingHom.ker ρ.eval • M := by
    suffices h1 : ∀ b, Submodule.Quotient.mk ((smallAction D g).act t (b * z)) ∈
        RingHom.ker ρ.eval • M by
      have h2 := h1 1
      rwa [one_mul] at h2
    induction hz using Submodule.span_induction with
    | mem z hz =>
      intro b
      obtain ⟨f, hf, rfl⟩ := hz
      have h1 := act_mul_sub_mul_mem (J := ⊥) (b := Fr f) (act := smallAction D g)
        (fun x => by rw [smallAction_map hFr, sub_self]; exact zero_mem _) b t
      rw [Submodule.mem_bot, sub_eq_zero] at h1
      have h2 : (smallAction D g).act t b * Fr f = Fr f * (smallAction D g).act t b :=
        Subalgebra.mem_center_iff.1 (hZ ⟨f, rfl⟩) _
      rw [h1, h2]
      have h3 : Submodule.Quotient.mk ((smallAction D g).act t b) ∈ M := ⟨_, fun x => by
        rw [← Module.End.mul_apply, ← map_mul, ht, map_smul, LinearMap.smul_apply, sub_self]
        exact zero_mem _, rfl⟩
      exact Submodule.smul_mem_smul (I := RingHom.ker ρ.eval) (r := RepRing.mk _ g f) hf h3
    | zero => simp
    | add x y _ _ hx hy =>
      intro b
      rw [mul_add, map_add]
      exact add_mem (hx b) (hy b)
    | smul c x _ hx =>
      intro b
      rw [smul_eq_mul, ← mul_assoc]
      exact hx _
  have key : M ≤ N ⊔ RingHom.ker ρ.eval • M := by
    rintro _ ⟨a, ha, rfl⟩
    choose C hC using fun i => hM (c i)
    let E : Module.End ℂ (invariantVectors φ) :=
      (π a).restrict fun w hw => apply_mem_invariantVectors h ha hw
    obtain ⟨z, hz⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1
      (hc ▸ Submodule.mem_top : E ∈ Submodule.span ℂ (Set.range fun i => θ (c i)))
    let b := ∑ i, z i • C i
    have hb : Submodule.Quotient.mk b ∈ N := by
      rw [← Submodule.mkQ_apply, map_sum]
      refine sum_mem fun i _ => ?_
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_smul, (hC i).2, ← hsmul]
      exact N.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
    have hNM : N ≤ M := Submodule.span_le.2 (by
      rintro _ ⟨i, rfl⟩
      exact hM (c i))
    have hab' : Submodule.Quotient.mk (a - b) ∈ M :=
      M.sub_mem (x := Submodule.Quotient.mk a) ⟨a, ha, rfl⟩ (hNM hb)
    have hab (x : SmallHopf G q) : (smallAction D g).act x (a - b) -
        Coalgebra.counit (R := ℂ) x • (a - b) ∈ momentIdeal D g := by
      obtain ⟨c, hc, hc'⟩ := hab'
      have h1 := (Submodule.Quotient.eq _).1 hc'
      have h2 : (smallAction D g).act x (c - (a - b)) ∈ momentIdeal D g := by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
        exact act_mem_momentIdeal x h1
      have h3 := sub_mem (add_mem (hc x) (Submodule.smul_of_tower_mem _
        (Coalgebra.counit (R := ℂ) x) h1)) h2
      rwa [map_sub, smul_sub, sub_add_sub_cancel, sub_sub_sub_cancel_left] at h3
    have hkill (w) (hw : w ∈ invariantVectors φ) : π (a - b) w = 0 := by
      have h1 := congrArg Subtype.val (LinearMap.congr_fun hz ⟨w, hw⟩)
      rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
      refine h1.symm.trans ?_
      rw [LinearMap.sum_apply, map_sum, LinearMap.sum_apply, AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul]
      exact congrArg (z i • ·) (hθ (c i) (C i) (hC i).2.symm ⟨w, hw⟩)
    obtain ⟨t', rfl⟩ := Ideal.Quotient.mk_surjective t
    obtain ⟨y, s, hs, hys⟩ := exists_act_eq_frobenius hD hFr h ht hy
    have h1 : π (y * (a - b)) ∈ (momentIdeal D g).map π := by
      rw [h.map_momentIdeal]
      refine mem_span_iff_forall_apply_eq_zero.2 fun w hw => ?_
      rw [map_mul, Module.End.mul_apply, hkill w hw, map_zero]
    obtain ⟨n, hn, hn'⟩ := (Ideal.mem_map_iff_of_surjective π h.surjective).1 h1
    have h2 := hspan (h.mem_span (y * (a - b) - n) (by rw [map_sub, hn', sub_self]))
    have h3 : Submodule.Quotient.mk ((smallAction D g).act (Ideal.Quotient.mk (kernel G q) t')
        (y * (a - b) - n)) = RepRing.mk (ClassicalFunctions G) g s •
          (Submodule.Quotient.mk (a - b) : moduliAlgebra D g ⧸ momentIdeal D g) := by
      refine (Submodule.Quotient.eq _).2 ?_
      have h4 := act_mul_sub_mul_mem hab y (Ideal.Quotient.mk (kernel G q) t')
      have h5 : (smallAction D g).act (Ideal.Quotient.mk (kernel G q) t') y = Fr s := hys
      rw [h5] at h4
      rw [map_sub, sub_right_comm]
      exact sub_mem h4 (act_mem_momentIdeal t'.1 hn)
    have h4 : Submodule.Quotient.mk (a - b) ∈ RingHom.ker ρ.eval • M := by
      have h5 : RepRing.mk (ClassicalFunctions G) g s - 1 ∈ RingHom.ker ρ.eval := by
        rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero]
        exact hs
      have h6 := sub_mem (h3 ▸ h2) (Submodule.smul_mem_smul h5 hab')
      rwa [sub_smul, one_smul, sub_sub_cancel] at h6
    have h5 := add_mem (Submodule.mem_sup_left hb) (Submodule.mem_sup_right h4)
    rwa [← Submodule.Quotient.mk_add, add_sub_cancel] at h5
  obtain ⟨s, hs, hsM⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (IsNoetherian.noetherian M) le_rfl key
  refine ⟨s, sub_eq_zero.1 ((congrArg _ (map_one ρ.eval).symm).trans
    ((map_sub _ _ _).symm.trans hs)), fun r => ?_⟩
  obtain ⟨f, hf⟩ := (Submodule.mem_span_range_iff_exists_fun _).1
    (hsM (Submodule.smul_mem_pointwise_smul _ s M (hM r)))
  exact ⟨f, hf.symm⟩

include hD hFr h ht hy hθ in
/-- **Elements whose values span generate** the quantised character variety near a good
representation. -/
theorem exists_eq_sum (hρ : ρ.IsGood) {FrS : CoordinateRing (ClassicalFunctions G) g →ₐ[ℂ]
      quantumCharacterVariety D g}
    (hFrS : ∀ f : FramedRing (ClassicalFunctions G) g,
      ∀ hf : RepRing.mk (ClassicalFunctions G) g f ∈ CoordinateRing (ClassicalFunctions G) g,
        (FrS ⟨RepRing.mk (ClassicalFunctions G) g f, hf⟩).1 = Submodule.Quotient.mk (Fr f))
    {ι : Type} [Fintype ι] {c : ι → quantumCharacterVariety D g}
    (hc : Submodule.span ℂ (Set.range fun i => θ (c i)) = ⊤) (r : quantumCharacterVariety D g) :
    ∃ (s : CoordinateRing (ClassicalFunctions G) g)
      (f : ι → CoordinateRing (ClassicalFunctions G) g),
      ρ.eval s = 1 ∧ FrS s * r = ∑ i, FrS (f i) * c i := by
  have hZ := SmallHopf.range_le_center hD hFr
  have := finiteType_classicalFunctions G
  have := isDomain_classicalFunctions G
  have : Algebra.FiniteType ℂ (RepRing (ClassicalFunctions G) g) := finiteType_repRing
  obtain ⟨s, hs, hsr⟩ := exists_forall_repAction_eq hD hFr h ht hy hθ hZ hc
  obtain ⟨μ, hμ⟩ := exists_isNormalizedIntegral_classicalFunctions G
  have hP : (repComodule (ClassicalFunctions G) g).IsAlgebraCoaction :=
    isAlgebraCoaction_repComodule
  have hrel {ξ : ClassicalFunctions G →ₗ[ℂ] ℂ} (hξ : ξ 1 = 1)
      {a : RepRing (ClassicalFunctions G) g} {f : ι → RepRing (ClassicalFunctions G) g}
      (hf : repAction hD hFr hZ a r.1 = ∑ i, repAction hD hFr hZ (f i) (c i).1) :
      repAction hD hFr hZ ((repComodule _ g).reynolds ξ a) r.1 =
        ∑ i, repAction hD hFr hZ ((repComodule _ g).reynolds ξ (f i)) (c i).1 := by
    have h1 : ∑ i : Option ι, repAction hD hFr hZ (i.elim a fun i => -f i)
        (i.elim r.1 fun i => (c i).1) = 0 := by
      simp [Fintype.sum_option, hf]
    have h2 := sum_repAction_reynolds hD hFr hZ hq.1 hξ (t := Finset.univ)
      (m := fun i : Option ι => i.elim r.1 fun i => (c i).1) (c := fun i => i.elim a fun i => -f i)
      (fun i _ => by cases i with | none => exact r.2 | some i => exact (c i).2)
      (h1 ▸ zero_mem _)
    rw [h1] at h2
    simpa [Fintype.sum_option, add_neg_eq_zero] using h2
  let J : Ideal (RepRing (ClassicalFunctions G) g) :=
    { carrier := {a | ∃ f : ι → RepRing (ClassicalFunctions G) g,
        repAction hD hFr hZ a r.1 = ∑ i, repAction hD hFr hZ (f i) (c i).1}
      add_mem' := by
        rintro a b ⟨f, hf⟩ ⟨f', hf'⟩
        refine ⟨f + f', ?_⟩
        simp only [map_add, LinearMap.add_apply, hf, hf', Pi.add_apply, Finset.sum_add_distrib]
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro b a ⟨f, hf⟩
        refine ⟨fun i => b * f i, ?_⟩
        simp only [smul_eq_mul, map_mul, Module.End.mul_apply, hf, map_sum] }
  obtain ⟨j, ⟨f, hf⟩, hj⟩ := exists_orbitMap_eq_one hP (J := J)
    (Checks.ClosedOrbits.isClosedOrbit_eval hρ.1) (fun x a ⟨f, hf⟩ => ⟨_, hrel (map_one x.hom) hf⟩)
    (hsr r) hs
  let avg (a : RepRing (ClassicalFunctions G) g) : CoordinateRing (ClassicalFunctions G) g :=
    ⟨(repComodule _ g).reynolds μ a,
      mem_invariants_iff.1 ((repComodule _ g).reynolds_mem_invariants hμ _)⟩
  have hmul (z : CoordinateRing (ClassicalFunctions G) g) (y : quantumCharacterVariety D g) :
      repAction hD hFr hZ z.1 y.1 = (FrS z * y).1 := by
    obtain ⟨z, hz⟩ := z
    obtain ⟨f, rfl⟩ : ∃ f, RepRing.mk _ g f = z := Ideal.Quotient.mk_surjective z
    exact (congrArg (quantumCharacterVariety.mulRight y) (hFrS f hz)).symm
  refine ⟨avg j, fun i => avg (f i), ?_, Subtype.ext ?_⟩
  · change ρ.eval ((repComodule _ g).reynolds μ j) = 1
    rw [← apply_orbitMap_linear hP, hj, hμ.map_one]
  · rw [← hmul]
    refine (hrel hμ.map_one hf).trans ?_
    let val : quantumCharacterVariety D g →+ moduliAlgebra D g ⧸ momentIdeal D g :=
      { toFun := Subtype.val, map_zero' := rfl, map_add' := fun _ _ => rfl }
    exact (Finset.sum_congr rfl fun i _ => hmul (avg (f i)) (c i)).trans
      (map_sum val (fun i => FrS (avg (f i)) * c i) _).symm

end StatementNotions.AzumayaFibre

end
