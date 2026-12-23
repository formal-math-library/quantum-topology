import Canon.Lemmas.Homology.KoszulExternal
import Mathlib.GroupTheory.Perm.Sign

/-!
# The order of the endomorphisms in a Koszul complex

The iterated cone of commuting endomorphisms does not depend on their order.

* `CochainComplex.nonempty_iteratedCone_comp_perm`
-/

noncomputable section

open CategoryTheory Limits HomologicalComplex

namespace CochainComplex

open HomComplex

variable {C : Type*} [Category C] [Preadditive C] [HasBinaryBiproducts C]
  {L : CochainComplex C ℤ}

/-- The inclusion of the target in a cone is equivariant. -/
theorem inr_coneEndo (f g : L ⟶ L) (h : f ≫ g = g ≫ f) :
    g ≫ mappingCone.inr f = mappingCone.inr f ≫ coneEndo f g h := by
  simp [coneEndo, mappingCone.map]

/-- The inclusion of the source in a cone is equivariant. -/
theorem inl_coneEndo (f g : L ⟶ L) (h : f ≫ g = g ≫ f) :
    (mappingCone.inl f).comp (Cochain.ofHom (coneEndo f g h)) (add_zero _) =
      (Cochain.ofHom g).comp (mappingCone.inl f) (zero_add _) := by
  simp [coneEndo, mappingCone.map]

/-- The exchange of two commuting endomorphisms in an iterated cone. -/
def coneSwap (f g : L ⟶ L) (h : f ≫ g = g ≫ f) :
    mappingCone (coneEndo f g h) ⟶ mappingCone (coneEndo g f h.symm) :=
  mappingCone.desc (coneEndo f g h)
    (mappingCone.descCochain f
      (-(mappingCone.inl g).comp (mappingCone.inl (coneEndo g f h.symm)) (show _ = -2 by rfl))
      ((mappingCone.inl g).comp (Cochain.ofHom (mappingCone.inr (coneEndo g f h.symm)))
        (add_zero (-1))) (by norm_num))
    (mappingCone.map f (coneEndo g f h.symm) (mappingCone.inr g) (mappingCone.inr g)
      (inr_coneEndo g f h.symm)) (by
      have e := mappingCone.map_comp f f (coneEndo g f h.symm) g g h (mappingCone.inr g)
        (mappingCone.inr g) (inr_coneEndo g f h.symm)
      have e' := congrArg (fun x => x.comp (Cochain.ofHom (mappingCone.inr (coneEndo g f h.symm)))
        (add_zero (-1))) (inl_coneEndo g f h.symm)
      simp only [Cochain.comp_assoc_of_second_is_zero_cochain,
        Cochain.comp_assoc_of_first_is_zero_cochain] at e'
      rw [show coneEndo f g h ≫ _ = _ from e.symm,
        mappingCone.δ_descCochain _ _ _ _ _ (by norm_num),
        mappingCone.ext_cochain_from_iff _ (-1) 0 (by norm_num)]
      constructor
      · simp [δ_comp _ _ (show -1 + -1 = -2 by rfl) 0 0 (-1) (by norm_num) (by norm_num)
          (by norm_num), mappingCone.map, e']
      · simp [mappingCone.map])

/-- A map out of the cone of an endomorphism of a cone is determined by its four components. -/
theorem coneEndo_hom_ext {f g : L ⟶ L} {h : f ≫ g = g ≫ f} {K : CochainComplex C ℤ}
    {a b : mappingCone (coneEndo f g h) ⟶ K}
    (h₁ : ∀ n, (mappingCone.inl f).v (n + 2) (n + 1) (by omega) ≫
      (mappingCone.inl (coneEndo f g h)).v (n + 1) n (by omega) ≫ a.f n =
      (mappingCone.inl f).v (n + 2) (n + 1) (by omega) ≫
      (mappingCone.inl (coneEndo f g h)).v (n + 1) n (by omega) ≫ b.f n)
    (h₂ : ∀ n, (mappingCone.inr f).f (n + 1) ≫
      (mappingCone.inl (coneEndo f g h)).v (n + 1) n (by omega) ≫ a.f n =
      (mappingCone.inr f).f (n + 1) ≫
      (mappingCone.inl (coneEndo f g h)).v (n + 1) n (by omega) ≫ b.f n)
    (h₃ : ∀ n, (mappingCone.inl f).v (n + 1) n (by omega) ≫
      (mappingCone.inr (coneEndo f g h)).f n ≫ a.f n =
      (mappingCone.inl f).v (n + 1) n (by omega) ≫ (mappingCone.inr (coneEndo f g h)).f n ≫ b.f n)
    (h₄ : ∀ n, (mappingCone.inr f).f n ≫ (mappingCone.inr (coneEndo f g h)).f n ≫ a.f n =
      (mappingCone.inr f).f n ≫ (mappingCone.inr (coneEndo f g h)).f n ≫ b.f n) : a = b := by
  ext n
  exact (mappingCone.ext_from_iff _ (n + 1) n rfl _ _).2
    ⟨(mappingCone.ext_from_iff _ (n + 2) (n + 1) (by omega) _ _).2 ⟨h₁ n, h₂ n⟩,
      (mappingCone.ext_from_iff _ (n + 1) n rfl _ _).2 ⟨h₃ n, h₄ n⟩⟩

variable (f g : L ⟶ L) (h : f ≫ g = g ≫ f)

@[reassoc]
theorem inl_inl_coneSwap (n : ℤ) : (mappingCone.inl f).v (n + 2) (n + 1) (by omega) ≫
      (mappingCone.inl (coneEndo f g h)).v (n + 1) n (by omega) ≫ (coneSwap f g h).f n =
    -(mappingCone.inl g).v (n + 2) (n + 1) (by omega) ≫
      (mappingCone.inl (coneEndo g f h.symm)).v (n + 1) n (by omega) := by
  simp only [coneSwap, mappingCone.inl_v_desc_f, mappingCone.inl_v_descCochain_v, Cochain.neg_v]
  exact congrArg _ (Cochain.comp_v _ _ _ _ _ _ _ _)

@[reassoc]
theorem inr_inl_coneSwap (n : ℤ) : (mappingCone.inr f).f (n + 1) ≫
      (mappingCone.inl (coneEndo f g h)).v (n + 1) n (by omega) ≫ (coneSwap f g h).f n =
    (mappingCone.inl g).v (n + 1) n (by omega) ≫ (mappingCone.inr (coneEndo g f h.symm)).f n := by
  simp [coneSwap]

@[reassoc]
theorem inl_inr_coneSwap (n : ℤ) : (mappingCone.inl f).v (n + 1) n (by omega) ≫
      (mappingCone.inr (coneEndo f g h)).f n ≫ (coneSwap f g h).f n =
    (mappingCone.inr g).f (n + 1) ≫
      (mappingCone.inl (coneEndo g f h.symm)).v (n + 1) n (by omega) := by
  simp [coneSwap, mappingCone.map]

@[reassoc]
theorem inr_inr_coneSwap (n : ℤ) : (mappingCone.inr f).f n ≫
      (mappingCone.inr (coneEndo f g h)).f n ≫ (coneSwap f g h).f n =
    (mappingCone.inr g).f n ≫ (mappingCone.inr (coneEndo g f h.symm)).f n := by
  simp [coneSwap, mappingCone.map]

/-- Exchanging twice is the identity. -/
theorem coneSwap_coneSwap : coneSwap f g h ≫ coneSwap g f h.symm = 𝟙 _ := by
  apply coneEndo_hom_ext <;> intro n
  · simp [inl_inl_coneSwap_assoc, inl_inl_coneSwap]
  · simp [inr_inl_coneSwap_assoc, inl_inr_coneSwap]
  · simp [inl_inr_coneSwap_assoc, inr_inl_coneSwap]
  · simp [inr_inr_coneSwap_assoc, inr_inr_coneSwap]

@[reassoc]
theorem inr_coneEndo_f (a : L ⟶ L) (ha : f ≫ a = a ≫ f) (n : ℤ) :
    (mappingCone.inr f).f n ≫ (coneEndo f a ha).f n = a.f n ≫ (mappingCone.inr f).f n := by
  simp [coneEndo, mappingCone.map]

@[reassoc]
theorem inl_coneEndo_f (a : L ⟶ L) (ha : f ≫ a = a ≫ f) (n m : ℤ) (hn : n + -1 = m) :
    (mappingCone.inl f).v n m hn ≫ (coneEndo f a ha).f m =
      a.f n ≫ (mappingCone.inl f).v n m hn := by
  simp [coneEndo, mappingCone.map]

/-- The exchange is natural in the complex. -/
theorem coneEndo_coneSwap (a : L ⟶ L) (hf : f ≫ a = a ≫ f) (hg : g ≫ a = a ≫ g) :
    coneEndo (coneEndo f g h) (coneEndo f a hf) (coneEndo_comm _ _ _ _ _ hg) ≫ coneSwap f g h =
      coneSwap f g h ≫
        coneEndo (coneEndo g f h.symm) (coneEndo g a hg) (coneEndo_comm _ _ _ _ _ hf) := by
  apply coneEndo_hom_ext <;> intro n
  · simp [inl_inl_coneSwap_assoc, inl_inl_coneSwap, inl_coneEndo_f, inl_coneEndo_f_assoc]
  · simp [inr_inl_coneSwap_assoc, inr_inl_coneSwap, inl_coneEndo_f_assoc, inr_coneEndo_f,
      inr_coneEndo_f_assoc]
  · simp [inl_inr_coneSwap_assoc, inl_inr_coneSwap, inl_coneEndo_f, inl_coneEndo_f_assoc,
      inr_coneEndo_f_assoc]
  · simp [inr_inr_coneSwap_assoc, inr_inr_coneSwap, inr_coneEndo_f, inr_coneEndo_f_assoc]

/-- The first two endomorphisms of an iterated cone may be exchanged. -/
theorem nonempty_iteratedCone_swap_zero_one {n : ℕ} (f : Fin (n + 2) → (L ⟶ L))
    (h : ∀ i j, f i ≫ f j = f j ≫ f i) :
    Nonempty (iteratedCone (n + 2) L f h ≅
      iteratedCone (n + 2) L (f ∘ Equiv.swap 0 1) fun _ _ => h _ _) := by
  have e : ∀ i, Fin.cons (α := fun _ => L ⟶ L) (f 1) (Fin.cons (α := fun _ => L ⟶ L) (f 0)
      fun i => f i.succ.succ) i = (f ∘ Equiv.swap 0 1) i := by
    refine Fin.cases (by simp) (Fin.cases (by simp) fun i => ?_)
    simp only [Fin.cons_succ, Function.comp_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (by simp [Fin.ext_iff])]
  obtain ⟨e₂⟩ := nonempty_iteratedCone_congr rfl (f ∘ Equiv.swap 0 1) _ (fun _ _ => h _ _)
    (fun i j => by rw [e, e]; exact h _ _) e
  refine ⟨?_ ≪≫ e₂.symm⟩
  exact iteratedConeIso n _ _ _ _
    { hom := coneSwap (f 0) (f 1) (h _ _)
      inv := coneSwap (f 1) (f 0) (h _ _)
      hom_inv_id := coneSwap_coneSwap _ _ _
      inv_hom_id := coneSwap_coneSwap _ _ _ } fun i =>
    coneEndo_coneSwap (f 0) (f 1) (h _ _) (f i.succ.succ) (h _ _) (h _ _)

/-- Two neighbouring endomorphisms of an iterated cone may be exchanged. -/
theorem nonempty_iteratedCone_swap : ∀ {n : ℕ} {L : CochainComplex C ℤ} (f : Fin (n + 1) → (L ⟶ L))
    (h : ∀ i j, f i ≫ f j = f j ≫ f i) (i : Fin n),
    Nonempty (iteratedCone (n + 1) L f h ≅
      iteratedCone (n + 1) L (f ∘ Equiv.swap i.castSucc i.succ) fun _ _ => h _ _)
  | n + 1, L, f, h, i => by
    refine Fin.cases (nonempty_iteratedCone_swap_zero_one f h) (fun i => ?_) i
    obtain ⟨e₁⟩ := nonempty_iteratedCone_swap (fun i => coneEndo (f 0) (f i.succ) (h _ _))
      (fun _ _ => coneEndo_comm _ _ _ _ _ (h _ _)) i
    have e : ∀ j, Fin.cons (α := fun _ => L ⟶ L) (f 0)
        (fun j => f (Equiv.swap i.castSucc i.succ j).succ) j =
          (f ∘ Equiv.swap i.succ.castSucc i.succ.succ) j := by
      rw [← Fin.succ_castSucc]
      refine Fin.cases ?_ fun j => ?_
      · rw [Fin.cons_zero, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne
          (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm]
      · rw [Fin.cons_succ, Function.comp_apply, (Fin.succ_injective _).swap_apply]
    obtain ⟨e₂⟩ := nonempty_iteratedCone_congr rfl (f ∘ Equiv.swap i.succ.castSucc i.succ.succ) _
      (fun _ _ => h _ _) (fun i j => by rw [e, e]; exact h _ _) e
    exact ⟨e₁ ≪≫ e₂.symm⟩

/-- **The order of the endomorphisms of an iterated cone does not matter.** -/
theorem nonempty_iteratedCone_comp_perm {n : ℕ} (f : Fin n → (L ⟶ L))
    (h : ∀ i j, f i ≫ f j = f j ≫ f i) (e : Equiv.Perm (Fin n)) :
    Nonempty (iteratedCone n L f h ≅ iteratedCone n L (f ∘ e) fun _ _ => h _ _) := by
  obtain _ | n := n
  · exact nonempty_iteratedCone_congr rfl _ _ _ _ fun i => i.elim0
  · have he : e ∈ Submonoid.closure (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]
      trivial
    induction he using Submonoid.closure_induction generalizing f with
    | mem e he =>
      obtain ⟨i, rfl⟩ := he
      exact nonempty_iteratedCone_swap f h i
    | one => exact ⟨Iso.refl _⟩
    | mul e e' _ _ he he' =>
      obtain ⟨i₁⟩ := he f h
      obtain ⟨i₂⟩ := he' (f ∘ e) fun _ _ => h _ _
      exact ⟨i₁ ≪≫ i₂⟩

end CochainComplex

end
