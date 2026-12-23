/-
Two product regions glued at both ends make a mapping torus.
-/
import Canon.Lemmas.Riemannian.Elliptisation.NecksCaps.Product
import Canon.Lemmas.Topology.MappingTorus.Cylinder

/-!
# A loop of two product regions

A Hausdorff space covered by two product regions that meet in both ends of each is the mapping
torus of a homeomorphism of the cross-section; so its fundamental group maps onto the integers
when the cross-section is path connected.

* `NecksCaps.exists_isPresentation_of_loop`: the presentation.
* `NecksCaps.exists_surjective_fundamentalGroup_of_loop`: the map onto the integers.
-/

open Set Topology

noncomputable section

namespace NecksCaps

variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] [CompactSpace S] [T2Space S]
  [T2Space X] {K L A B : Set X}

omit [CompactSpace S] [T2Space S] [T2Space X] in
/-- The homeomorphism between the cross-sections of two product regions with an end in common. -/
theorem exists_homeomorph_of_common_end {e f : S × Icc (0 : ℝ) 1 → X} (he : IsEmbedding e)
    (hf : IsEmbedding f) {i j : Icc (0 : ℝ) 1}
    (h : range (fun θ => e (θ, i)) = range fun θ => f (θ, j)) :
    ∃ η : S ≃ₜ S, ∀ θ, f (η θ, j) = e (θ, i) := by
  let a := (he.comp (isEmbedding_prodMkLeft i)).toHomeomorph
  let b := (hf.comp (isEmbedding_prodMkLeft j)).toHomeomorph
  refine ⟨a.trans ((Homeomorph.setCongr h).trans b.symm), fun θ => ?_⟩
  exact congrArg Subtype.val (b.apply_symm_apply (Homeomorph.setCongr h (a θ)))

/-- **Two product regions glued at both ends make a mapping torus.** -/
theorem exists_isPresentation_of_loop (h₁ : IsProductBetween S K A B)
    (h₂ : IsProductBetween S L A B) (hu : K ∪ L = univ) (hi : K ∩ L = A ∪ B) :
    ∃ (φ : S ≃ₜ S) (q : S × ℝ → X), MappingTorusB.IsPresentation φ q := by
  obtain ⟨e, he, rfl, rfl, rfl⟩ := h₁
  obtain ⟨f, hf, rfl, hB, hA⟩ := h₂.symm
  set i₀ : Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.2 zero_le_one⟩
  set i₁ : Icc (0 : ℝ) 1 := ⟨1, right_mem_Icc.2 zero_le_one⟩
  obtain ⟨η, hη⟩ := exists_homeomorph_of_common_end he hf hB.symm
  obtain ⟨κ, hκ⟩ := exists_homeomorph_of_common_end hf he hA
  let g : S × Icc (0 : ℝ) 1 → X := fun q => if (q.2 : ℝ) ≤ 1 / 2 then
    e (q.1, projIcc 0 1 zero_le_one (2 * (q.2 : ℝ))) else
    f (η q.1, projIcc 0 1 zero_le_one (2 * (q.2 : ℝ) - 1))
  have hge : ∀ q : S × Icc (0 : ℝ) 1, (q.2 : ℝ) ≤ 1 / 2 →
      g q = e (q.1, projIcc 0 1 zero_le_one (2 * (q.2 : ℝ))) := fun q hq => if_pos hq
  have hgf : ∀ q : S × Icc (0 : ℝ) 1, 1 / 2 ≤ (q.2 : ℝ) →
      g q = f (η q.1, projIcc 0 1 zero_le_one (2 * (q.2 : ℝ) - 1)) := fun q hq => by
    rcases lt_or_eq_of_le hq with hlt | heq
    · exact if_neg (not_le.2 hlt)
    · rw [hge q heq.ge, projIcc_of_right_le zero_le_one (by linarith),
        projIcc_of_le_left zero_le_one (by linarith)]
      exact (hη q.1).symm
  have hg : Continuous g := by
    refine continuous_if_le (by fun_prop) continuous_const
      (he.continuous.comp (continuous_fst.prodMk (continuous_projIcc.comp (by fun_prop)))).continuousOn
      (hf.continuous.comp ((η.continuous.comp continuous_fst).prodMk
        (continuous_projIcc.comp (by fun_prop)))).continuousOn fun q hq => ?_
    rw [← hge q hq.le, hgf q hq.ge]
  set φ : S ≃ₜ S := (η.trans κ).symm
  have hends : ∀ θ : S, g (θ, i₀) = g (φ θ, i₁) := fun θ => by
    rw [hge _ (by show (0 : ℝ) ≤ 1 / 2; norm_num), hgf _ (by show 1 / 2 ≤ (1 : ℝ); norm_num),
      projIcc_of_le_left zero_le_one (by show 2 * (0 : ℝ) ≤ 0; norm_num),
      projIcc_of_right_le zero_le_one (by show (1 : ℝ) ≤ 2 * 1 - 1; norm_num)]
    show e (θ, i₀) = f (η (φ θ), i₁)
    rw [← hκ]
    exact congrArg (fun z => e (z, i₀)) ((η.trans κ).apply_symm_apply θ).symm
  have hsurj : Function.Surjective g := fun x => by
    rcases hu.ge (mem_univ x) with ⟨⟨θ, t⟩, rfl⟩ | ⟨⟨θ, t⟩, rfl⟩
    · refine ⟨(θ, ⟨(t : ℝ) / 2, by linarith [t.2.1], by linarith [t.2.2]⟩), ?_⟩
      rw [hge _ (by show (t : ℝ) / 2 ≤ 1 / 2; linarith [t.2.2])]
      refine congrArg e (Prod.ext rfl ?_)
      show projIcc 0 1 zero_le_one (2 * ((t : ℝ) / 2)) = t
      rw [show 2 * ((t : ℝ) / 2) = t by ring, projIcc_val]
    · refine ⟨(η.symm θ, ⟨((t : ℝ) + 1) / 2, by linarith [t.2.1], by linarith [t.2.2]⟩), ?_⟩
      rw [hgf _ (by show 1 / 2 ≤ ((t : ℝ) + 1) / 2; linarith [t.2.1])]
      refine congrArg f (Prod.ext (η.apply_symm_apply θ) ?_)
      show projIcc 0 1 zero_le_one (2 * (((t : ℝ) + 1) / 2) - 1) = t
      rw [show 2 * (((t : ℝ) + 1) / 2) - 1 = t by ring, projIcc_val]
  have key : ∀ a b : S × Icc (0 : ℝ) 1, (a.2 : ℝ) ≤ 1 / 2 → 1 / 2 ≤ (b.2 : ℝ) → g a = g b →
      a = b ∨ ((a.2 : ℝ) = 0 ∧ (b.2 : ℝ) = 1 ∧ b.1 = φ a.1) := fun a b ha hb hab => by
    rw [hge a ha, hgf b hb] at hab
    have hmem := hi.le (show e (a.1, projIcc 0 1 zero_le_one (2 * (a.2 : ℝ))) ∈ range e ∩ range f
      from ⟨mem_range_self _, ⟨_, hab.symm⟩⟩)
    rcases hmem with ⟨θ, hθ⟩ | ⟨θ, hθ⟩
    · have h₁ := he.injective hθ
      have h₂ := hf.injective (((hκ (κ.symm θ)).symm.trans
        (congrArg (fun z => e (z, i₀)) (κ.apply_symm_apply θ))).trans (hθ.trans hab))
      have e₁ : θ = a.1 := (congrArg (fun z : S × Icc (0 : ℝ) 1 => z.1) h₁ :)
      have e₂ : (0 : ℝ) = projIcc 0 1 zero_le_one (2 * (a.2 : ℝ)) :=
        (congrArg (fun z : S × Icc (0 : ℝ) 1 => (z.2 : ℝ)) h₁ :)
      have e₃ : κ.symm θ = η b.1 := (congrArg (fun z : S × Icc (0 : ℝ) 1 => z.1) h₂ :)
      have e₄ : (1 : ℝ) = projIcc 0 1 zero_le_one (2 * (b.2 : ℝ) - 1) :=
        (congrArg (fun z : S × Icc (0 : ℝ) 1 => (z.2 : ℝ)) h₂ :)
      rw [projIcc_of_mem zero_le_one ⟨by linarith [a.2.2.1], by linarith⟩] at e₂
      rw [projIcc_of_mem zero_le_one ⟨by linarith, by linarith [b.2.2.2]⟩] at e₄
      simp only at e₂ e₄
      refine Or.inr ⟨by linarith, by linarith, ?_⟩
      show b.1 = η.symm (κ.symm a.1)
      rw [← e₁, e₃, η.symm_apply_apply]
    · have h₁ := he.injective hθ
      have h₂ := hf.injective ((hη θ).trans (hθ.trans hab))
      have e₁ : θ = a.1 := (congrArg (fun z : S × Icc (0 : ℝ) 1 => z.1) h₁ :)
      have e₂ : (1 : ℝ) = projIcc 0 1 zero_le_one (2 * (a.2 : ℝ)) :=
        (congrArg (fun z : S × Icc (0 : ℝ) 1 => (z.2 : ℝ)) h₁ :)
      have e₃ : η θ = η b.1 := (congrArg (fun z : S × Icc (0 : ℝ) 1 => z.1) h₂ :)
      have e₄ : (0 : ℝ) = projIcc 0 1 zero_le_one (2 * (b.2 : ℝ) - 1) :=
        (congrArg (fun z : S × Icc (0 : ℝ) 1 => (z.2 : ℝ)) h₂ :)
      rw [projIcc_of_mem zero_le_one ⟨by linarith [a.2.2.1], by linarith⟩] at e₂
      rw [projIcc_of_mem zero_le_one ⟨by linarith, by linarith [b.2.2.2]⟩] at e₄
      simp only at e₂ e₄
      exact Or.inl (Prod.ext (e₁.symm.trans (η.injective e₃)) (Subtype.ext (by linarith)))
  have hsame : ∀ a b : S × Icc (0 : ℝ) 1, ((a.2 : ℝ) = 0 ∧ (b.2 : ℝ) = 1 ∧ b.1 = φ a.1) →
      MappingTorusB.SameOrbit φ (a.1, (a.2 : ℝ)) (b.1, (b.2 : ℝ)) := fun a b h => by
    refine ⟨1, ?_⟩
    rw [MappingTorusB.shift_one_apply, h.2.2, h.2.1, h.1, zero_add]
  obtain ⟨q, hq, -⟩ := MappingTorusB.exists_isPresentation_of_cylinder (φ := φ) ⟨g, hg⟩ hsurj
    fun a b => by
      refine ⟨fun hab => ?_, ?_⟩
      · change g a = g b at hab
        rcases le_total (a.2 : ℝ) (1 / 2) with ha | ha <;>
          rcases le_total (b.2 : ℝ) (1 / 2) with hb | hb
        · rw [hge a ha, hge b hb] at hab
          have h₁ := he.injective hab
          have e₁ : (projIcc 0 1 zero_le_one (2 * (a.2 : ℝ)) : ℝ) =
              projIcc 0 1 zero_le_one (2 * (b.2 : ℝ)) :=
            (congrArg (fun z : S × Icc (0 : ℝ) 1 => (z.2 : ℝ)) h₁ :)
          rw [projIcc_of_mem zero_le_one ⟨by linarith [a.2.2.1], by linarith⟩,
            projIcc_of_mem zero_le_one ⟨by linarith [b.2.2.1], by linarith⟩] at e₁
          simp only at e₁
          have e₀ : a.1 = b.1 := (congrArg (fun z : S × Icc (0 : ℝ) 1 => z.1) h₁ :)
          rw [e₀,
            show (a.2 : ℝ) = b.2 by linarith]
          exact MappingTorusB.SameOrbit.refl _ _
        · rcases key a b ha hb hab with rfl | h
          exacts [MappingTorusB.SameOrbit.refl _ _, hsame a b h]
        · rcases key b a hb ha hab.symm with rfl | h
          exacts [MappingTorusB.SameOrbit.refl _ _, (hsame b a h).symm]
        · rw [hgf a ha, hgf b hb] at hab
          have h₁ := hf.injective hab
          have e₁ : (projIcc 0 1 zero_le_one (2 * (a.2 : ℝ) - 1) : ℝ) =
              projIcc 0 1 zero_le_one (2 * (b.2 : ℝ) - 1) :=
            (congrArg (fun z : S × Icc (0 : ℝ) 1 => (z.2 : ℝ)) h₁ :)
          rw [projIcc_of_mem zero_le_one ⟨by linarith, by linarith [a.2.2.2]⟩,
            projIcc_of_mem zero_le_one ⟨by linarith, by linarith [b.2.2.2]⟩] at e₁
          simp only at e₁
          have e₀ : η a.1 = η b.1 := (congrArg (fun z : S × Icc (0 : ℝ) 1 => z.1) h₁ :)
          rw [η.injective e₀,
            show (a.2 : ℝ) = b.2 by linarith]
          exact MappingTorusB.SameOrbit.refl _ _
      · rintro ⟨n, hn⟩
        obtain ⟨θ, t⟩ := a
        obtain ⟨θ', t'⟩ := b
        have h₁ : θ' = (φ ^ n) θ := (congrArg Prod.fst hn :)
        have h₂ : (t' : ℝ) = t + n := (congrArg Prod.snd hn :)
        have hn1 : n = 0 ∨ n = 1 ∨ n = -1 := by
          have hlo : (-2 : ℤ) < n := by
            exact_mod_cast (show ((-2 : ℤ) : ℝ) < n by push_cast; linarith [t.2.2, t'.2.1])
          have hhi : n < 2 := by
            exact_mod_cast (show (n : ℝ) < ((2 : ℤ) : ℝ) by push_cast; linarith [t.2.1, t'.2.2])
          omega
        change g (θ, t) = g (θ', t')
        rcases hn1 with rfl | rfl | rfl
        · rw [h₁, show t' = t from Subtype.ext (by push_cast at h₂; linarith), zpow_zero]
          rfl
        · push_cast at h₂
          rw [show t = i₀ from Subtype.ext (by show (t : ℝ) = 0; linarith [t.2.1, t'.2.2]),
            show t' = i₁ from Subtype.ext (by show (t' : ℝ) = 1; linarith [t.2.1, t'.2.2]), h₁,
            zpow_one]
          exact hends θ
        · push_cast at h₂
          rw [show t = i₁ from Subtype.ext (by show (t : ℝ) = 1; linarith [t.2.2, t'.2.1]),
            show t' = i₀ from Subtype.ext (by show (t' : ℝ) = 0; linarith [t.2.2, t'.2.1]), h₁,
            hends]
          rw [show φ ((φ ^ (-1 : ℤ)) θ) = θ by
            rw [zpow_neg_one]; exact φ.apply_symm_apply θ]
  exact ⟨φ, q, hq⟩

/-- A space covered by two product regions glued at both ends has a fundamental group which maps
onto the integers. -/
theorem exists_surjective_fundamentalGroup_of_loop [PathConnectedSpace S]
    (h₁ : IsProductBetween S K A B) (h₂ : IsProductBetween S L A B) (hu : K ∪ L = univ)
    (hi : K ∩ L = A ∪ B) (m : X) :
    ∃ F : FundamentalGroup X m →* Multiplicative ℤ, Function.Surjective F := by
  obtain ⟨φ, q, hq⟩ := exists_isPresentation_of_loop h₁ h₂ hu hi
  exact hq.exists_surjective_fundamentalGroup m

end NecksCaps

end
