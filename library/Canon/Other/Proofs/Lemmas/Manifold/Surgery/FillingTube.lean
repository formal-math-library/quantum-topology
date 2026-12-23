import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FillingUnique

/-!
# The open tube of a filling

The solid torus of a filling of one collared torus continues across its boundary, through the
collar, as an open tube.

## Main results

* `Canon.IsDehnFillingBy.exists_openTube`
-/

noncomputable section

open Set Topology

namespace Canon

open SolidTorus

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {e : Torus → M} {s : Slope}
  {j : M → N} {h : SolidTorus → N}

/-- A point of the torus and a depth, as a point outside the open unit tube. -/
private def outward (q : Torus × Ici (0 : ℝ)) : Circle × ℂ :=
  (q.1.1, ((1 + q.2 : ℝ) : ℂ) * q.1.2)

/-- The points outside the open unit tube are those of a torus times a half-line. -/
private theorem isClosedEmbedding_outward : IsClosedEmbedding outward ∧
    range outward = {x : Circle × ℂ | 1 ≤ ‖x.2‖} := by
  have hn : ∀ q : Torus × Ici (0 : ℝ), ‖((1 + q.2 : ℝ) : ℂ) * q.1.2‖ = 1 + q.2 := fun q => by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith [q.2.2.out])]
  let φ : Torus × Ici (0 : ℝ) ≃ₜ {x : Circle × ℂ // 1 ≤ ‖x.2‖} :=
    { toFun := fun q => ⟨outward q, by
        show 1 ≤ ‖((1 + q.2 : ℝ) : ℂ) * q.1.2‖
        rw [hn]; linarith [q.2.2.out]⟩
      invFun := fun q => ((q.1.1, ⟨q.1.2 / (‖q.1.2‖ : ℂ), mem_sphere_zero_iff_norm.2 (by
          rw [norm_div, Complex.norm_real, norm_norm,
            div_self (ne_of_gt (lt_of_lt_of_le one_pos q.2))])⟩),
        ⟨‖q.1.2‖ - 1, sub_nonneg.2 q.2⟩)
      left_inv := fun q => by
        refine Prod.ext (Prod.ext rfl (Subtype.ext ?_)) (Subtype.ext ?_)
        · simp only [outward, hn]
          exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (by linarith [q.2.2.out]))
        · simp only [outward, hn]
          ring
      right_inv := fun q => by
        refine Subtype.ext (Prod.ext rfl ?_)
        simp only [outward, add_sub_cancel]
        exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (ne_of_gt (lt_of_lt_of_le one_pos q.2)))
      continuous_toFun := by unfold outward; fun_prop
      continuous_invFun := by
        refine Continuous.prodMk (Continuous.prodMk (by fun_prop) (Continuous.subtype_mk ?_ _))
          (Continuous.subtype_mk (by fun_prop) _)
        exact (continuous_snd.comp continuous_subtype_val).div (by fun_prop)
          fun q => Complex.ofReal_ne_zero.2 (ne_of_gt (lt_of_lt_of_le one_pos q.2)) }
  have hcl : IsClosed {x : Circle × ℂ | 1 ≤ ‖x.2‖} := isClosed_le continuous_const (by fun_prop)
  refine ⟨hcl.isClosedEmbedding_subtypeVal.comp φ.isClosedEmbedding, ?_⟩
  refine Subset.antisymm (range_subset_iff.2 fun q => (φ q).2) fun x hx => ?_
  exact ⟨φ.symm ⟨x, hx⟩, congrArg Subtype.val (φ.apply_symm_apply ⟨x, hx⟩)⟩

/-- The solid torus of a filling and a collar of the filled torus together fill an open tube. -/
theorem IsDehnFillingBy.exists_openTube
    (hf : IsDehnFillingBy (fun _ : Unit => e) (fun _ => s) j fun _ => h)
    {c : C(Torus × Ici (0 : ℝ), M)} (hc : IsOpenEmbedding c)
    (hc0 : ∀ z, c (z, ⟨0, self_mem_Ici⟩) = e z) :
    ∃ σ : Circle × ℂ → N, IsOpenEmbedding σ ∧ range σ = range h ∪ j '' range c := by
  obtain ⟨ψ, hψ⟩ := hf.exists_gluingMap ()
  obtain ⟨hout, hout_range⟩ := isClosedEmbedding_outward
  have hj := hf.isClosedEmbedding
  have hh := hf.isClosedEmbedding_solidTorus ()
  have hinter : range j ∩ range h = h '' boundary := hf.inter_eq ()
  have hunion : range j ∪ range h = univ := by simpa [iUnion_const] using hf.union_eq_univ
  classical
  let inner : {x : Circle × ℂ | ‖x.2‖ ≤ 1} → N := fun x =>
    h (x.1.1, ⟨x.1.2, mem_closedBall_zero_iff.2 x.2⟩)
  let σ : Circle × ℂ → N := fun x => if hx : ‖x.2‖ ≤ 1 then inner ⟨x, hx⟩ else
    j (Function.extend outward (fun q => c (ψ q.1, q.2)) (fun _ => e (1, 1)) x)
  have hσh : ∀ p : SolidTorus, σ (p.1, p.2) = h p := fun p => by
    have hp : ‖(p.2 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 p.2.2
    simp only [σ, dif_pos hp]
    rfl
  have hn : ∀ q : Torus × Ici (0 : ℝ), ‖(outward q).2‖ = 1 + q.2 := fun q => by
    show ‖((1 + q.2 : ℝ) : ℂ) * q.1.2‖ = _
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith [q.2.2.out])]
  have hσc : ∀ q : Torus × Ici (0 : ℝ), σ (outward q) = j (c (ψ q.1, q.2)) := fun q => by
    by_cases hq : ‖(outward q).2‖ ≤ 1
    · have h0 : (q.2 : ℝ) = 0 := le_antisymm (by rw [hn] at hq; linarith) q.2.2
      simp only [σ, dif_pos hq]
      rw [show q.2 = (⟨0, self_mem_Ici⟩ : Ici (0 : ℝ)) from Subtype.ext h0, hc0, hψ]
      exact congrArg h (Prod.ext rfl (Subtype.ext (by simp [outward, h0, boundaryMap])))
    · simp only [σ, dif_neg hq]
      rw [hout.injective.extend_apply]
  set A : Set N := range h ∪ j '' range c
  have hA : IsOpen A := by
    have : A = (j '' (range c)ᶜ)ᶜ := by
      refine Subset.antisymm ?_ fun x hx => ?_
      · rintro x (⟨p, rfl⟩ | ⟨m, hm, rfl⟩) ⟨m', hm', he⟩
        · obtain ⟨b, ⟨t, rfl⟩, hb⟩ : h p ∈ h '' boundary := hinter ▸ ⟨⟨m', he⟩, mem_range_self p⟩
          rw [← hψ, ← he] at hb
          exact hm' ⟨(ψ t, ⟨0, self_mem_Ici⟩), (hc0 _).trans (hj.injective hb)⟩
        · exact hm' (hj.injective he ▸ hm)
      · rcases (hunion ▸ mem_univ x : x ∈ range j ∪ range h) with ⟨m, rfl⟩ | hxh
        · exact Or.inr ⟨m, not_not.1 fun hm => hx ⟨m, hm, rfl⟩, rfl⟩
        · exact Or.inl hxh
    rw [this]
    exact (hj.isClosedMap _ hc.isOpen_range.isClosed_compl).isOpen_compl
  have hmem : ∀ x, σ x ∈ A := fun x => by
    by_cases hx : ‖x.2‖ ≤ 1
    · exact Or.inl ⟨_, (hσh (x.1, ⟨x.2, mem_closedBall_zero_iff.2 hx⟩)).symm⟩
    · obtain ⟨q, rfl⟩ : x ∈ range outward := hout_range ▸ (not_le.1 hx).le
      rw [hσc]
      exact Or.inr ⟨_, mem_range_self _, rfl⟩
  have hcont : Continuous σ := by
    have h1 : ContinuousOn σ {x | ‖x.2‖ ≤ 1} := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine (hh.continuous.comp (?_ : Continuous fun x : {x : Circle × ℂ | ‖x.2‖ ≤ 1} =>
        ((x.1.1, ⟨x.1.2, mem_closedBall_zero_iff.2 x.2⟩) : SolidTorus))).congr fun x => ?_
      · exact Continuous.prodMk (by fun_prop) (Continuous.subtype_mk (by fun_prop) _)
      · exact (hσh _).symm
    have h2 : ContinuousOn σ {x | 1 ≤ ‖x.2‖} := by
      rw [← hout_range, ← image_univ, hout.isInducing.continuousOn_image_iff, continuousOn_univ]
      refine (hj.continuous.comp (c.continuous.comp
        ((ψ.continuous.comp continuous_fst).prodMk continuous_snd))).congr fun q => (hσc q).symm
    rw [← continuousOn_univ, show (univ : Set (Circle × ℂ)) =
      {x | ‖x.2‖ ≤ 1} ∪ {x | 1 ≤ ‖x.2‖} from (eq_univ_of_forall fun x =>
        (le_total ‖x.2‖ 1 : x ∈ {x : Circle × ℂ | ‖x.2‖ ≤ 1} ∪ {x | 1 ≤ ‖x.2‖})).symm]
    exact h1.union_of_isClosed h2 (isClosed_le (by fun_prop) continuous_const)
      (isClosed_le continuous_const (by fun_prop))
  have hmeet : ∀ (p : SolidTorus) (q : Torus × Ici (0 : ℝ)),
      h p = j (c (ψ q.1, q.2)) → ((p.1, (p.2 : ℂ)) : Circle × ℂ) = outward q := fun p q he => by
    obtain ⟨_, ⟨t, rfl⟩, hb⟩ : h p ∈ h '' boundary := hinter ▸ ⟨⟨_, he.symm⟩, mem_range_self p⟩
    obtain rfl := hh.injective hb
    rw [← hψ, ← hc0] at he
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hc.injective (hj.injective he))
    obtain rfl := ψ.injective h1
    refine Prod.ext rfl ?_
    show _ = ((1 + (q.2 : ℝ) : ℝ) : ℂ) * _
    rw [← congrArg Subtype.val h2]
    simp [boundaryMap]
  have hinj : Function.Injective σ := by
    have hcases : ∀ x : Circle × ℂ, (∃ p : SolidTorus, (p.1, (p.2 : ℂ)) = x) ∨
        ∃ q, outward q = x := fun x => by
      rcases le_total ‖x.2‖ 1 with hx | hx
      · exact Or.inl ⟨(x.1, ⟨x.2, mem_closedBall_zero_iff.2 hx⟩), rfl⟩
      · exact Or.inr (hout_range ▸ hx : x ∈ range outward)
    intro x y hxy
    rcases hcases x with ⟨p, rfl⟩ | ⟨q, rfl⟩ <;> rcases hcases y with ⟨p', rfl⟩ | ⟨q', rfl⟩ <;>
      simp only [hσh, hσc] at hxy
    · rw [hh.injective hxy]
    · exact hmeet p q' hxy
    · exact (hmeet p' q hxy.symm).symm
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hc.injective (hj.injective hxy))
      exact congrArg outward (Prod.ext (ψ.injective h1) h2)
  let σA : Circle × ℂ → A := codRestrict σ A hmem
  have hclosed : IsClosedMap σA := fun F hF => by
    have hin : IsClosed (h '' {p : SolidTorus | ((p.1, (p.2 : ℂ)) : Circle × ℂ) ∈ F}) :=
      hh.isClosedMap _ (hF.preimage (by fun_prop))
    set G : Set (Torus × Ici (0 : ℝ)) := Prod.map ψ id '' (outward ⁻¹' F)
    have hG : IsClosed G :=
      (ψ.prodCongr (Homeomorph.refl _)).isClosedMap _ (hF.preimage hout.continuous)
    obtain ⟨F', hF', hFG⟩ := hc.isEmbedding.isInducing.isClosed_iff.1 hG
    have : σA '' F = Subtype.val ⁻¹'
        (h '' {p : SolidTorus | ((p.1, (p.2 : ℂ)) : Circle × ℂ) ∈ F} ∪ j '' F') := by
      ext ⟨y, hy⟩
      constructor
      · rintro ⟨x, hx, hxy⟩
        obtain rfl : σ x = y := congrArg Subtype.val hxy
        rcases le_total ‖x.2‖ 1 with h1 | h1
        · exact Or.inl ⟨(x.1, ⟨x.2, mem_closedBall_zero_iff.2 h1⟩), hx, (hσh _).symm⟩
        · obtain ⟨q, rfl⟩ : x ∈ range outward := hout_range ▸ h1
          exact Or.inr ⟨_, (Set.ext_iff.1 hFG (ψ q.1, q.2)).2 ⟨q, hx, rfl⟩, (hσc q).symm⟩
      · rintro (⟨p, hp, hpy⟩ | ⟨m, hm, hmy⟩)
        · exact ⟨_, hp, Subtype.ext ((hσh p).trans hpy)⟩
        · change j m = y at hmy
          obtain ⟨q, rfl⟩ : m ∈ range c := by
            rcases hy with ⟨p, rfl⟩ | ⟨m', hm', rfl⟩
            · obtain ⟨_, ⟨t, rfl⟩, hb⟩ : h p ∈ h '' boundary :=
                hinter ▸ ⟨⟨m, hmy⟩, mem_range_self p⟩
              rw [← hψ, ← hmy] at hb
              exact ⟨_, (hc0 _).trans (hj.injective hb)⟩
            · exact hj.injective hmy ▸ hm'
          obtain ⟨q', hq', rfl⟩ := (Set.ext_iff.1 hFG q).1 hm
          exact ⟨_, hq', Subtype.ext ((hσc q').trans hmy)⟩
    rw [this]
    exact (hin.union (hj.isClosedMap _ hF')).preimage continuous_subtype_val
  have hsurj : Function.Surjective σA := fun ⟨y, hy⟩ => by
    rcases hy with ⟨p, rfl⟩ | ⟨_, ⟨q, rfl⟩, rfl⟩
    · exact ⟨_, Subtype.ext (hσh p)⟩
    · exact ⟨outward (ψ.symm q.1, q.2), Subtype.ext ((hσc _).trans (by
        rw [ψ.apply_symm_apply]))⟩
  have hσA : IsClosedEmbedding σA := .of_continuous_injective_isClosedMap (hcont.subtype_mk _)
    (fun x y hxy => hinj (congrArg Subtype.val hxy)) hclosed
  refine ⟨σ, hA.isOpenEmbedding_subtypeVal.comp
    ⟨hσA.isEmbedding, hsurj.range_eq ▸ isOpen_univ⟩, ?_⟩
  show range (Subtype.val ∘ σA) = A
  rw [hsurj.range_comp, Subtype.range_coe]

end Canon

end
