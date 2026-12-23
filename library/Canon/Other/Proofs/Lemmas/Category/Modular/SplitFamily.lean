import Canon.Other.Proofs.Category.ScalarEnd
import Canon.Other.Proofs.Category.Pivotal
import Canon.Other.Proofs.Lemmas.Category.Semisimple
import Canon.Other.Proofs.Lemmas.Category.Split.Semisimple

/-!
# The simple classes of a split semisimple category as splitting families

If the simple objects of a semisimple category have scalar endomorphisms, then a set of
representatives of the simple classes is a splitting family. In a pivotal category the duals of the
representatives form one too, because the dual of such an object is again simple.
-/

open CategoryTheory MonoidalCategory Limits

namespace Canon

universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [IsSemisimpleCategory C] [∀ s : SimpleClass C, HasScalarEnd_o k s.rep]

/-- The representatives of the simple classes form a splitting family. -/
theorem isSplittingFamily_simpleRep :
    IsSplittingFamily k (SimpleClass.rep : SimpleClass C → C) where
  eq_zero s t hst f := by
    by_contra hf
    have := isIso_of_hom_simple hf
    exact hst (SimpleClass.eq_of_iso (asIso f))
  exists_smul s f := ⟨endScalar k f, (endScalar_smul_id f).symm⟩
  id_ne_zero s := id_nonzero s.rep
  id_mem_span X := by
    obtain ⟨n, f, p, q, hf, -, htot⟩ :=
      (IsSemisimpleCategory.isSemisimpleObject X).exists_total
    rw [← htot]
    refine Submodule.sum_mem _ fun i _ => Submodule.subset_span ?_
    have := hf i
    obtain ⟨e⟩ := SimpleClass.rep_mk (f i)
    exact ⟨SimpleClass.mk (f i), p i ≫ e.inv, e.hom ≫ q i, by simp⟩

omit [∀ s : SimpleClass C, HasScalarEnd_o k s.rep] in
/-- In a semisimple category an object with scalar endomorphisms is simple. -/
theorem simple_of_hasScalarEnd (X : C) [HasScalarEnd_o k X] : Simple X := by
  obtain ⟨n, f, hf, b, ⟨hb⟩, ⟨e⟩⟩ := IsSemisimpleCategory.isSemisimpleObject X
  have hX : 𝟙 X ≠ 0 := fun h0 => one_ne_zero (α := k) <|
    (HasScalarEnd_o.bijective_smul_id (k := k) (X := X)).1 (by simp [h0])
  let P : Fin n → (X ⟶ X) := fun i => e.hom ≫ b.π i ≫ b.ι i ≫ e.inv
  have hP : ∀ i, P i ≠ 0 := fun i h0 => by
    have := hf i
    refine id_nonzero (f i) ?_
    have := congrArg (fun g => b.ι i ≫ e.inv ≫ g ≫ e.hom ≫ b.π i) h0
    simpa [P] using this
  have hPP : ∀ i j, i ≠ j → P i ≫ P j = 0 := fun i j hij => by
    simp [P, bicone_ι_π_ne_assoc b hij]
  have hsub : ∀ i j : Fin n, i = j := by
    intro i j
    by_contra hij
    have := congrArg (endScalar k) (hPP i j hij)
    have h0 : endScalar k (0 : X ⟶ X) = 0 := endScalar_eq_iff.2 (by simp)
    rw [endScalar_comp, h0] at this
    rcases mul_eq_zero.1 this with h | h
    · exact hP i (by rw [← endScalar_smul_id (k := k) (P i), h, zero_smul])
    · exact hP j (by rw [← endScalar_smul_id (k := k) (P j), h, zero_smul])
  have htot : ∑ i, b.π i ≫ b.ι i = 𝟙 b.pt := IsBilimit.total hb
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    refine absurd ?_ hX
    rw [← e.hom_inv_id, ← Category.id_comp e.inv, ← htot]
    simp
  · let i₀ : Fin n := ⟨0, hn⟩
    have : Subsingleton (Fin n) := ⟨hsub⟩
    have hid : b.π i₀ ≫ b.ι i₀ = 𝟙 b.pt := by
      rw [← htot, Fintype.sum_subsingleton _ i₀]
    have := hf i₀
    exact Simple.of_iso (e ≪≫ ⟨b.π i₀, b.ι i₀, hid, bicone_ι_π_self b i₀⟩)

variable [MonoidalCategory C] [RigidCategory C] [PivotalCategory C]

omit [Abelian C] [IsSemisimpleCategory C] in
/-- In a pivotal category every morphism between duals is the mate of exactly one morphism. -/
theorem rightAdjointMate_bijective (X Y : C) :
    Function.Bijective fun f : X ⟶ Y => fᘁ := by
  have key : ∀ (X Y : C) (f : X ⟶ Y), f =
      (PivotalCategory.pivotalIso X).hom ≫ (fᘁ)ᘁ ≫ (PivotalCategory.pivotalIso Y).inv :=
    fun X Y f => by
      rw [← PivotalCategory.pivotalIso_naturality_assoc, Iso.hom_inv_id, Category.comp_id]
  have inj : ∀ X Y : C, Function.Injective fun f : X ⟶ Y => fᘁ := fun X Y f g h => by
    simp only at h
    rw [key X Y f, key X Y g, h]
  refine ⟨inj X Y, fun g => ⟨(PivotalCategory.pivotalIso X).hom ≫ gᘁ ≫
    (PivotalCategory.pivotalIso Y).inv, ?_⟩⟩
  refine inj _ _ ?_
  change (((PivotalCategory.pivotalIso X).hom ≫ gᘁ ≫ (PivotalCategory.pivotalIso Y).inv)ᘁ)ᘁ = gᘁ
  have h := key X Y ((PivotalCategory.pivotalIso X).hom ≫ gᘁ ≫
    (PivotalCategory.pivotalIso Y).inv)
  rw [cancel_epi, cancel_mono] at h
  exact h.symm

variable [MonoidalPreadditive C] [MonoidalLinear k C]

omit [IsSemisimpleCategory C] [∀ (s : SimpleClass C), HasScalarEnd_o k s.rep] in
/-- The dual of an object with scalar endomorphisms has scalar endomorphisms. -/
theorem hasScalarEnd_rightDual (X : C) [HasScalarEnd_o k X] : HasScalarEnd_o k Xᘁ := by
  have hs : (fun c : k => c • 𝟙 (Xᘁ : C)) =
      (fun f : X ⟶ X => fᘁ) ∘ fun c : k => c • 𝟙 X := by
    funext c
    simp only [Function.comp_apply]
    rw [← rightAdjointMate_id (X := X)]
    simp [rightAdjointMate]
  refine ⟨?_⟩
  rw [hs]
  exact (rightAdjointMate_bijective X X).comp HasScalarEnd_o.bijective_smul_id

variable [Finite (SimpleClass C)]

/-- The duals of the representatives of the simple classes form a splitting family. -/
theorem isSplittingFamily_rightDual :
    IsSplittingFamily k (fun s : SimpleClass C => (s.repᘁ : C)) := by
  have hsimple : ∀ s : SimpleClass C, Simple (s.repᘁ : C) := fun s =>
    have := hasScalarEnd_rightDual k s.rep
    simple_of_hasScalarEnd k _
  have hinj : Function.Injective fun s : SimpleClass C =>
      haveI := hsimple s; SimpleClass.mk (s.repᘁ : C) := fun s t h => by
    have := hsimple s
    have := hsimple t
    obtain ⟨e⟩ := SimpleClass.mk_eq_mk_iff.1 h
    exact SimpleClass.eq_of_iso ((PivotalCategory.pivotalIso s.rep) ≪≫
      (rightDualMapIso e).symm ≪≫ (PivotalCategory.pivotalIso t.rep).symm)
  have hs := isSplittingFamily_simpleRep k (C := C)
  refine ⟨fun s t hst f => ?_, fun s f => ?_, fun s => ?_, fun X => ?_⟩
  · by_contra hf
    have := hsimple s
    have := hsimple t
    have := isIso_of_hom_simple hf
    exact hst (hinj (SimpleClass.mk_eq_mk_iff.2 ⟨asIso f⟩))
  · have := hasScalarEnd_rightDual k s.rep
    exact ⟨endScalar k f, (endScalar_smul_id f).symm⟩
  · have := hsimple s
    exact id_nonzero _
  · refine Submodule.span_le.2 ?_ (hs.id_mem_span X)
    rintro f ⟨t, u, v, rfl⟩
    obtain ⟨s, hst⟩ := (Finite.surjective_of_injective hinj) t
    refine Submodule.subset_span ⟨s, ?_⟩
    have := hsimple s
    simp only at hst
    subst hst
    obtain ⟨e⟩ := SimpleClass.rep_mk (s.repᘁ : C)
    exact ⟨u ≫ e.hom, e.inv ≫ v, by simp⟩

end Canon
