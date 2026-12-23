import Canon.Lemmas.Supplements.WebsterWilliamson.TorsionFreeQuotients

/-!
# Adic systems of flat modules

The kernels in an exact sequence of adic systems of flat modules are adic systems of flat modules.
It is enough that the sequence is exact in level one.

## Main definition

* `Supplements.WebsterWilliamson.IsAdicFlat ℓ H`: the projective system `H` is adic, and its
  objects are flat over the rings `ℤ / ℓ ^ m`.

## Main result

* `Supplements.WebsterWilliamson.isAdicFlat_of_exact`: the kernels.
-/

open CategoryTheory Limits Opposite WebsterWilliamson FurtherNotions.WebsterWilliamson

noncomputable section

namespace Supplements.WebsterWilliamson

variable {A : Type*} [Category* A] [Abelian A] {ℓ : ℕ}

/-- A projective system is an adic system of flat modules over the rings `ℤ / ℓ ^ m`. -/
def IsAdicFlat (ℓ : ℕ) (H : ℕᵒᵖ ⥤ A) : Prop :=
  IsAdicSystem ℓ H ∧ ∀ m : ℕ, HasRoots ℓ 1 m (H.obj (op (m + 1)))

/-- In an adic system of flat modules, the first object is the kernel of the transition maps. -/
theorem IsAdicFlat.exists_mono {H : ℕᵒᵖ ⥤ A} (h : IsAdicFlat ℓ H) (m : ℕ) :
    ∃ ν : H.obj (op 1) ⟶ H.obj (op (m + 1)), Mono ν ∧
      H.map (homOfLE m.succ_pos).op ≫ ν = ℓ ^ m • 𝟙 _ ∧
        ∃ w : ν ≫ H.map (homOfLE m.le_succ).op = 0, (ShortComplex.mk _ _ w).Exact := by
  obtain ⟨ν, hν⟩ := exists_map_comp_eq_smul h.1 m.succ_pos
  replace hν : H.map (homOfLE m.succ_pos).op ≫ ν = ℓ ^ m • 𝟙 (H.obj (op (m + 1))) := hν
  let π : H.obj (op (m + 1)) ⟶ H.obj (op 1) := H.map (homOfLE m.succ_pos).op
  have : Epi π := epi_map_of_le h.1 m.succ_pos
  have h₁ : ℓ ^ 1 • 𝟙 (H.obj (op 1)) = 0 := by
    obtain ⟨w, -⟩ := exact_map_of_le h.1 le_rfl (i := 1)
    have e : H.map (homOfLE (le_refl 1)).op = 𝟙 _ := H.map_id _
    rwa [e, Category.comp_id] at w
  obtain ⟨w, ⟨hw⟩⟩ := h.1 m
  refine ⟨ν, Preadditive.mono_of_cancel_zero ν fun {X} x hx ↦ ?_, hν, ?_, ?_⟩
  · obtain ⟨Y, q, hq, y, hy⟩ := surjective_up_to_refinements_of_epi π x
    obtain ⟨Z, r, hr, z, hz⟩ := hasRoots_of_add_eq (h.2 m) rfl y (by
      rw [← Category.comp_id y, ← Preadditive.comp_nsmul, ← hν, ← Category.assoc, ← hy,
        Category.assoc, hx, comp_zero])
    rw [← cancel_epi q, ← cancel_epi r, hy, ← Category.assoc, hz, Preadditive.nsmul_comp,
      ← Category.comp_id (z ≫ π), ← Preadditive.comp_nsmul, h₁]
    simp
  · rw [← cancel_epi π, ← Category.assoc, hν, w, comp_zero]
  · refine (ShortComplex.exact_iff_exact_up_to_refinements _).2 fun X x hx ↦ ?_
    obtain ⟨Y, q, hq, y, hy⟩ :=
      (ShortComplex.exact_of_g_is_cokernel (.mk _ _ w) hw).exact_up_to_refinements x hx
    exact ⟨Y, q, hq, y ≫ π, hy.trans ((congrArg (y ≫ ·) hν.symm).trans (Category.assoc _ _ _).symm)⟩

theorem comp_app_of_comp_eq_smul {V W : ℕᵒᵖ ⥤ A} (hV : IsAdicFlat ℓ V) (f : V ⟶ W) {m : ℕ}
    {ν : V.obj (op 1) ⟶ V.obj (op (m + 1))} {ν' : W.obj (op 1) ⟶ W.obj (op (m + 1))}
    (hν : V.map (homOfLE m.succ_pos).op ≫ ν = ℓ ^ m • 𝟙 _)
    (hν' : W.map (homOfLE m.succ_pos).op ≫ ν' = ℓ ^ m • 𝟙 _) :
    ν ≫ f.app (op (m + 1)) = f.app (op 1) ≫ ν' := by
  have := epi_map_of_le hV.1 m.succ_pos
  rw [← cancel_epi (V.map (homOfLE m.succ_pos).op)]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hν).trans (Eq.trans ?_
    ((congrArg (f.app _ ≫ ·) hν').symm.trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ ν') (f.naturality _).symm).trans (Category.assoc _ _ _))))))
  simp

/-- Let `V ⟶ W ⟶ X` be maps of adic systems of flat modules. If they are exact in level one, then
the kernel of the first map is an adic system of flat modules. -/
theorem isAdicFlat_of_exact {K V W X : ℕᵒᵖ ⥤ A} {i : K ⟶ V} {f : V ⟶ W} {g : W ⟶ X}
    (hV : IsAdicFlat ℓ V) (hW : IsAdicFlat ℓ W) (hX : IsAdicFlat ℓ X) (hi : ∀ m, Mono (i.app m))
    (hif : ∀ m, ∃ w, (ShortComplex.mk (i.app m) (f.app m) w).Exact)
    (hfg : ∀ m, f.app m ≫ g.app m = 0) (hfg' : (ShortComplex.mk _ _ (hfg (op 1))).Exact) :
    IsAdicFlat ℓ K := by
  choose hif₀ hif using hif
  choose a ha₁ ha₂ ha₃ ha₄ using hV.exists_mono
  choose b hb₁ hb₂ hb₃ hb₄ using hW.exists_mono
  choose c hc₁ hc₂ hc₃ hc₄ using hX.exists_mono
  have hK (m : ℕ) : Epi (K.map (homOfLE m.le_succ).op) := by
    refine (epi_iff_surjective_up_to_refinements _).2 fun {Y} y ↦ ?_
    have := epi_map_of_le hV.1 m.le_succ
    obtain ⟨Y₁, q₁, _, x, hx⟩ := surjective_up_to_refinements_of_epi
      (V.map (homOfLE m.le_succ).op) (y ≫ i.app (op m))
    obtain ⟨Y₂, q₂, _, w, hw⟩ := (hb₄ m).exact_up_to_refinements (x ≫ f.app (op (m + 1))) (by
      dsimp
      rw [Category.assoc, ← f.naturality, ← reassoc_of% hx, hif₀, comp_zero, comp_zero])
    obtain ⟨Y₃, q₃, _, v, hv⟩ := hfg'.exact_up_to_refinements w ((cancel_mono (c m)).1 (by
      dsimp at hw ⊢
      rw [Category.assoc, ← comp_app_of_comp_eq_smul hW g (hb₂ m) (hc₂ m), ← reassoc_of% hw,
        hfg]
      simp))
    have := hi (op m)
    have : Mono (ShortComplex.mk (i.app (op (m + 1))) _ (hif₀ _)).f := hi (op (m + 1))
    have hz : (q₃ ≫ q₂ ≫ x - v ≫ a m) ≫ f.app (op (m + 1)) = 0 := by
      dsimp at hw hv
      rw [Preadditive.sub_comp, Category.assoc, Category.assoc, hw, Category.assoc,
        comp_app_of_comp_eq_smul hV f (ha₂ m) (hb₂ m), reassoc_of% hv, sub_self]
    refine ⟨Y₃, q₃ ≫ q₂ ≫ q₁, inferInstance, (hif (op (m + 1))).lift _ hz,
      (cancel_mono (i.app (op m))).1 ?_⟩
    have h := (hif (op (m + 1))).lift_f _ hz
    dsimp at h
    rw [Category.assoc _ (K.map _), i.naturality, reassoc_of% h, Preadditive.sub_comp]
    simp [hx, ha₃]
  have hK₁ (m : ℕ) : Epi (K.map (homOfLE m.succ_pos).op) := by
    induction m with
    | zero => exact inferInstanceAs (Epi (K.map (𝟙 (op 1))))
    | succ m ih =>
      have := hK (m + 1)
      have e : K.map (homOfLE (m + 1).succ_pos).op =
        K.map (homOfLE (m + 1).le_succ).op ≫ K.map (homOfLE m.succ_pos).op := K.map_comp _ _
      rw [e]
      exact epi_comp _ _
  have key (m : ℕ) {Y : A} (y : Y ⟶ K.obj (op (m + 1)))
      (hy : y ≫ i.app _ ≫ V.map (homOfLE m.le_succ).op = 0) :
      ∃ (Y' : A) (q : Y' ⟶ Y) (_ : Epi q) (z : Y' ⟶ K.obj (op (m + 1))), q ≫ y = ℓ ^ m • z := by
    have := hi (op (m + 1))
    have : Mono (ShortComplex.mk (i.app (op 1)) _ (hif₀ _)).f := hi (op 1)
    obtain ⟨Y₁, q₁, _, v, hv⟩ := (ha₄ m).exact_up_to_refinements (y ≫ i.app (op (m + 1)))
      ((Category.assoc _ _ _).trans hy)
    dsimp at hv
    have hv' : v ≫ f.app (op 1) = 0 := (cancel_mono (b m)).1 (by
      rw [Category.assoc, ← comp_app_of_comp_eq_smul hV f (ha₂ m) (hb₂ m), ← reassoc_of% hv, hif₀]
      simp)
    have h := (hif (op 1)).lift_f v hv'
    dsimp at h
    have := hK₁ m
    obtain ⟨Y₂, q₂, _, z, hz⟩ := surjective_up_to_refinements_of_epi
      (K.map (homOfLE m.succ_pos).op) ((hif (op 1)).lift v hv')
    refine ⟨Y₂, q₂ ≫ q₁, inferInstance, z, (cancel_mono (i.app (op (m + 1)))).1 ?_⟩
    rw [Category.assoc, Category.assoc, hv, ← h, Category.assoc, reassoc_of% hz,
      i.naturality_assoc, ha₂]
    simp
  have hV' (m : ℕ) : (ℓ ^ m • 𝟙 (V.obj (op (m + 1)))) ≫ V.map (homOfLE m.le_succ).op = 0 :=
    (hV.1 m).choose
  have hV'' (m : ℕ) {Y : A} (y : Y ⟶ V.obj (op (m + 1))) :
      (ℓ ^ m • y) ≫ V.map (homOfLE m.le_succ).op = 0 := by
    rw [← Category.comp_id y, ← Preadditive.comp_nsmul, Category.assoc, hV', comp_zero]
  refine ⟨fun m ↦ ?_, fun m X x hx ↦ ?_⟩
  · have := hi (op m)
    have w : (ℓ ^ m • 𝟙 (K.obj (op (m + 1)))) ≫ K.map (homOfLE m.le_succ).op = 0 := by
      rw [← cancel_mono (i.app (op m)), Category.assoc, i.naturality, zero_comp,
        ← hV'' m (i.app (op (m + 1)))]
      simp
    have : Epi (ShortComplex.mk _ _ w).g := hK m
    have h : (ShortComplex.mk _ _ w).Exact :=
      (ShortComplex.exact_iff_exact_up_to_refinements _).2 fun Y y hy ↦ by
        obtain ⟨Z, q, _, z, hz⟩ := key m y (by
          dsimp at hy
          rw [← i.naturality, reassoc_of% hy, zero_comp])
        exact ⟨Z, q, inferInstance, z, hz.trans (by simp)⟩
    exact ⟨w, ⟨h.gIsCokernel⟩⟩
  · obtain ⟨Y, q, _, y, hy⟩ := hV.2 m (x ≫ i.app _) (by
      rw [← Preadditive.nsmul_comp, hx, zero_comp])
    obtain ⟨Z, r, _, z, hz⟩ := key m (q ≫ x) (by
      rw [Category.assoc, reassoc_of% hy, hV''])
    exact ⟨Z, r ≫ q, inferInstance, z, (Category.assoc _ _ _).trans hz⟩

section

variable {A B : Type*} [Category* A] [Abelian A] [Category* B] [Abelian B] {ℓ : ℕ} {H : ℕᵒᵖ ⥤ A}

/-- A projective system is an adic system of flat modules, if two kinds of sequences are exact. -/
theorem isAdicFlat_iff : IsAdicFlat ℓ H ↔ ∀ m : ℕ, Epi (H.map (homOfLE m.le_succ).op) ∧
    (∃ w : (ℓ ^ m • 𝟙 (H.obj (op (m + 1)))) ≫ H.map (homOfLE m.le_succ).op = 0,
      (ShortComplex.mk _ _ w).Exact) ∧
    ∃ w : (ℓ ^ m • 𝟙 (H.obj (op (m + 1)))) ≫ (ℓ • 𝟙 _) = 0, (ShortComplex.mk _ _ w).Exact := by
  refine ⟨fun h m ↦ ⟨epi_map_of_le h.1 _, exact_map_of_le h.1 _, ?_, ?_⟩,
    fun h ↦ ⟨fun m ↦ ?_, fun m X x hx ↦ ?_⟩⟩
  · obtain ⟨w, -⟩ := exact_map_of_le h.1 (m + 1).le_refl
    have e : H.map (homOfLE (m + 1).le_refl).op = 𝟙 _ := H.map_id _
    rw [e, Category.comp_id] at w
    rw [Preadditive.nsmul_comp, Category.id_comp, smul_smul, ← pow_succ, w]
  · refine (ShortComplex.exact_iff_exact_up_to_refinements _).2 fun X x hx ↦ ?_
    obtain ⟨Y, q, hq, y, hy⟩ := h.2 m x (by simpa using hx)
    exact ⟨Y, q, hq, y, hy.trans (by simp)⟩
  · obtain ⟨_, ⟨w, hw⟩, -⟩ := h m
    have : Epi (ShortComplex.mk _ _ w).g := ‹_›
    exact ⟨w, ⟨hw.gIsCokernel⟩⟩
  · obtain ⟨-, -, w, hw⟩ := h m
    obtain ⟨Y, q, hq, y, hy⟩ := hw.exact_up_to_refinements x (by simpa using hx)
    exact ⟨Y, q, hq, y, hy.trans (by simp)⟩

/-- Exact functors preserve adic systems of flat modules. -/
theorem IsAdicFlat.map (h : IsAdicFlat ℓ H) (G : A ⥤ B) [G.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] : IsAdicFlat ℓ (H ⋙ G) := isAdicFlat_iff.2 fun m ↦ by
  obtain ⟨h₁, ⟨w, h₂⟩, w', h₃⟩ := isAdicFlat_iff.1 h m
  have e (i : ℕ) : i • 𝟙 (G.obj (H.obj (op (m + 1)))) = G.map (i • 𝟙 _) := by
    rw [G.map_nsmul, G.map_id]
  refine ⟨G.map_epi _, ?_, ?_⟩
  · dsimp
    rw [e]
    exact ⟨_, h₂.map G⟩
  · dsimp
    rw [e, e]
    exact ⟨_, h₃.map G⟩

theorem IsAdicFlat.of_iso {H' : ℕᵒᵖ ⥤ A} (e : H ≅ H') (h : IsAdicFlat ℓ H) : IsAdicFlat ℓ H' :=
  isAdicFlat_iff.2 fun m ↦ by
    obtain ⟨h₁, ⟨w, h₂⟩, w', h₃⟩ := isAdicFlat_iff.1 h m
    have h₄ := e.hom.naturality (homOfLE m.le_succ).op
    have h₅ (i : ℕ) : e.hom.app (op (m + 1)) ≫ (i • 𝟙 _) = (i • 𝟙 _) ≫ e.hom.app _ := by simp
    have : Epi (H'.map (homOfLE m.le_succ).op) := by
      have := epi_comp (H.map (homOfLE m.le_succ).op) (e.hom.app (op m))
      rw [h₄] at this
      exact epi_of_epi (e.hom.app (op (m + 1))) _
    refine ⟨this, ⟨?_, (ShortComplex.exact_iff_of_iso (ShortComplex.isoMk (e.app _) (e.app _)
      (e.app _) (h₅ _) h₄.symm)).1 h₂⟩, ⟨?_, (ShortComplex.exact_iff_of_iso
        (ShortComplex.isoMk (e.app _) (e.app _) (e.app _) (h₅ _) (h₅ _))).1 h₃⟩⟩
    · rw [← cancel_epi (e.hom.app _), reassoc_of% h₅, ← h₄, reassoc_of% w, zero_comp, comp_zero]
    · rw [← cancel_epi (e.hom.app _), reassoc_of% h₅, h₅, reassoc_of% w', zero_comp, comp_zero]

end

end Supplements.WebsterWilliamson
