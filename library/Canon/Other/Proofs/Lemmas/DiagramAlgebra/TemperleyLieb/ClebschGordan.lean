import Canon.Other.Proofs.DiagramAlgebra.TemperleyLieb.JonesWenzl
import Canon.Other.Proofs.DiagramAlgebra.TemperleyLieb.Semisimplification
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.CapKill
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.JonesWenzl
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.TensorIdeal

/-!
# Juxtaposition with one strand

In the idempotent completion of the Temperley–Lieb category juxtaposition is linear in each
variable, and the juxtaposition of a Jones–Wenzl idempotent with one strand is the direct sum of
the images of its two neighbours.
-/

noncomputable section

universe u

namespace Canon

open CategoryTheory CategoryTheory.Idempotents MonoidalCategory

namespace PlanarMatching

/-- A matching whose juxtaposition with one strand is the identity is itself the identity. -/
theorem eq_id_of_tensor_id_one {n : ℕ} {D : PlanarMatching n n}
    (h : D.tensor (PlanarMatching.id 1) = PlanarMatching.id (n + 1)) : D = PlanarMatching.id n := by
  refine PlanarMatching.ext (funext fun x => ?_)
  have h' := congrArg (fun E => E.partner (tensorEquiv n n 1 1 (Sum.inl x))) h
  simp only [tensor_partner, Sum.map_inl, id_partner] at h'
  refine Sum.inl_injective ((tensorEquiv n n 1 1).injective (h'.trans ?_))
  rcases x with i | i <;> rfl

end PlanarMatching

namespace TL

section Ring

variable {R : Type u} [CommRing R] {δ : R}

/-- Adding a strand on the right preserves the coefficient of the identity. -/
theorem idCoeff_tensorHom_id_one {n : ℕ} (x : TLCat.of δ n ⟶ TLCat.of δ n) :
    idCoeff (End.of (tensorHom δ x (𝟙 (TLCat.of δ 1)))) = idCoeff (End.of x) := by
  induction x using hom_induction with
  | h0 => rw [zero_tensorHom]; exact (map_zero _).trans (map_zero _).symm
  | hadd x y hx hy =>
    rw [add_tensorHom]
    exact (map_add idCoeff _ _).trans ((congrArg₂ (· + ·) hx hy).trans (map_add idCoeff _ _).symm)
  | hsingle D a =>
    rw [smul_tensorHom, ← diagram_id, tensorHom_diagram]
    refine (map_smul idCoeff a (diagram δ (D.tensor (PlanarMatching.id 1)))).trans
      (Eq.trans ?_ (map_smul idCoeff a (diagram δ D)).symm)
    rw [idCoeff_diagram, idCoeff_diagram]
    by_cases hD : D = PlanarMatching.id n
    · subst hD
      rw [if_pos (PlanarMatching.tensor_id n 1), if_pos rfl]
    · rw [if_neg fun h => hD (PlanarMatching.eq_id_of_tensor_id_one h), if_neg hD]

instance (P : Karoubi (TLCat δ)) : (tensorLeft P).Additive where
  map_add {_ _} f g := Karoubi.hom_ext _ _ (tensorHom_add P.p f.f g.f)

instance (P : Karoubi (TLCat δ)) : (tensorLeft P).Linear R where
  map_smul f r := Karoubi.hom_ext _ _ (tensorHom_smul P.p f.f r)

instance (Q : Karoubi (TLCat δ)) : (tensorRight Q).Additive where
  map_add {_ _} f g := Karoubi.hom_ext _ _ (add_tensorHom f.f g.f Q.p)

instance (Q : Karoubi (TLCat δ)) : (tensorRight Q).Linear R where
  map_smul f r := Karoubi.hom_ext _ _ (smul_tensorHom f.f Q.p r)

end Ring

section Field

variable {K : Type u} [Field K] {δ : K}

/-- A Jones–Wenzl idempotent absorbs a smaller one next to a strand. -/
theorem IsJonesWenzl.comp_tensorHom_id_one {n : ℕ} {f : TemperleyLieb δ n}
    {g : TemperleyLieb δ (n + 1)} (hf : IsJonesWenzl f) (hg : IsJonesWenzl g) :
    g.asHom ≫ tensorHom δ f.asHom (𝟙 (TLCat.of δ 1)) = g.asHom ∧
      tensorHom δ f.asHom (𝟙 (TLCat.of δ 1)) ≫ g.asHom = g.asHom := by
  have hc : idCoeff (End.of (tensorHom δ f.asHom (𝟙 (TLCat.of δ 1)))) = 1 :=
    (idCoeff_tensorHom_id_one f.asHom).trans hf.idCoeff_eq_one
  exact ⟨(hg.isInternalClasp.mul_eq' _).trans (by rw [hc, one_smul]),
    (hg.isInternalClasp.mul_eq _).trans (by rw [hc, one_smul])⟩

variable {b : ℕ} (f₀ : TemperleyLieb δ b) (f₁ : TemperleyLieb δ (b + 1))
  (f₂ : TemperleyLieb δ (b + 2))

/-- The idempotent next to one strand is the sum of its two neighbours, when the middle idempotent
satisfies Wenzl's recursion and the traces do not vanish. -/
theorem exists_decomposition_tensorObj_one (h₀ : IsJonesWenzl f₀) (h₁ : IsJonesWenzl f₁)
    (h₂ : IsJonesWenzl f₂) (ht₁ : closureTrace f₁.asHom ≠ 0)
    (horth : ∀ x : TLCat.of δ b ⟶ TLCat.of δ (b + 2), f₀.asHom ≫ x ≫ f₂.asHom = 0)
    (horth' : ∀ x : TLCat.of δ (b + 2) ⟶ TLCat.of δ b, f₂.asHom ≫ x ≫ f₀.asHom = 0)
    (hrec : f₂.asHom = tensorHom δ (n := b + 1) (m := b + 1) f₁.asHom (𝟙 (TLCat.of δ 1)) -
      (closureTrace f₀.asHom / closureTrace f₁.asHom) •
        (tensorHom δ (n := b + 1) (m := b + 1) f₁.asHom (𝟙 (TLCat.of δ 1)) ≫
          tensorHom δ (n := b) (m := b) (n' := 2) (m' := 2) (𝟙 (TLCat.of δ b))
            (diagram δ PlanarMatching.cap ≫ diagram δ PlanarMatching.cup) ≫
          tensorHom δ (n := b + 1) (m := b + 1) f₁.asHom (𝟙 (TLCat.of δ 1)))) :
    let X := idempotentObj f₁ h₁.isIdempotentElem ⊗
      idempotentObj (1 : TemperleyLieb δ 1) IsIdempotentElem.one
    ∃ (p₀ : X ⟶ idempotentObj f₀ h₀.isIdempotentElem)
      (i₀ : idempotentObj f₀ h₀.isIdempotentElem ⟶ X)
      (p₂ : X ⟶ idempotentObj f₂ h₂.isIdempotentElem)
      (i₂ : idempotentObj f₂ h₂.isIdempotentElem ⟶ X),
      p₀ ≫ i₀ + p₂ ≫ i₂ = 𝟙 X ∧ i₀ ≫ p₀ = 𝟙 _ ∧ i₂ ≫ p₂ = 𝟙 _ ∧ i₀ ≫ p₂ = 0 ∧ i₂ ≫ p₀ = 0 := by
  intro X
  set g : TLCat.of δ (b + 2) ⟶ TLCat.of δ (b + 2) :=
    tensorHom δ (n := b + 1) (m := b + 1) f₁.asHom (𝟙 (TLCat.of δ 1)) with hg
  set capT : TLCat.of δ (b + 2) ⟶ TLCat.of δ b :=
    tensorHom δ (m := b) (m' := 0) (𝟙 (TLCat.of δ b)) (diagram δ PlanarMatching.cap) with hcapT
  set cupT : TLCat.of δ b ⟶ TLCat.of δ (b + 2) :=
    tensorHom δ (n := b) (n' := 0) (𝟙 (TLCat.of δ b)) (diagram δ PlanarMatching.cup) with hcupT
  set E : TLCat.of δ (b + 2) ⟶ TLCat.of δ (b + 2) :=
    tensorHom δ (n := b) (m := b) (n' := 2) (m' := 2) (𝟙 (TLCat.of δ b))
      (diagram δ PlanarMatching.cap ≫ diagram δ PlanarMatching.cup) with hE
  have hgg : g ≫ g = g := by
    rw [hg, tensorHom_comp, Category.comp_id]
    exact congrArg (tensorHom δ · _) h₁.isIdempotentElem.eq
  have hff : f₀.asHom ≫ f₀.asHom = f₀.asHom := h₀.isIdempotentElem.eq
  have hff₂ : f₂.asHom ≫ f₂.asHom = f₂.asHom := h₂.isIdempotentElem.eq
  have hgf : g ≫ f₂.asHom = f₂.asHom := (h₁.comp_tensorHom_id_one h₂).2
  have hfg : f₂.asHom ≫ g = f₂.asHom := (h₁.comp_tensorHom_id_one h₂).1
  have hgcap : g ≫ capT ≫ f₀.asHom = g ≫ capT := by
    have h : capT ≫ f₀.asHom = tensorHom δ f₀.asHom (𝟙 (TLCat.of δ 2)) ≫ capT := by
      rw [hcapT]
      conv_lhs => rw [← tensorHom_id_zero f₀.asHom]
      rw [tensorHom_comp, tensorHom_comp]
      simp
    rw [h, tensorHom_id_two, ← Category.assoc, hg, tensorHom_comp,
      (h₀.comp_tensorHom_id_one h₁).1, Category.comp_id]
  have hEsplit : capT ≫ cupT = E := by
    rw [hcapT, hcupT, tensorHom_comp, Category.comp_id]
  have hπι : (g ≫ capT ≫ f₀.asHom) ≫ f₀.asHom ≫ cupT ≫ g = g ≫ E ≫ g := by
    rw [Category.assoc, Category.assoc, ← Category.assoc f₀.asHom, hff, reassoc_of% hgcap,
      reassoc_of% hEsplit]
  obtain ⟨c, hc⟩ : ∃ c, (f₀.asHom ≫ cupT ≫ g) ≫ g ≫ capT ≫ f₀.asHom = c • f₀.asHom := by
    refine ⟨idCoeff (End.of (cupT ≫ g ≫ g ≫ capT)), ?_⟩
    have h : f₀.asHom ≫ (cupT ≫ g ≫ g ≫ capT) =
        idCoeff (End.of (cupT ≫ g ≫ g ≫ capT)) • f₀.asHom :=
      h₀.isInternalClasp.mul_eq' (End.of _)
    have h' := congrArg (· ≫ f₀.asHom) h
    simp only [Category.assoc, Linear.smul_comp, hff] at h'
    simpa using h'
  have hct : c * closureTrace f₀.asHom = closureTrace f₁.asHom := by
    rw [← smul_eq_mul, ← map_smul, ← hc, closureTrace_comp_comm]
    simp only [Category.assoc]
    rw [← Category.assoc f₀.asHom, hff, reassoc_of% hgcap, reassoc_of% hEsplit,
      closureTrace_comp_comm, Category.assoc, hgg, closureTrace_comp_comm, hg]
    exact closureTrace_markov_right f₁.asHom
  set r := closureTrace f₀.asHom / closureTrace f₁.asHom with hr
  have hrc : r * c = 1 := by
    rw [hr, div_mul_eq_mul_div, div_eq_one_iff_eq ht₁, mul_comm, hct]
  have hsum : r • (g ≫ E ≫ g) + f₂.asHom = g := by rw [hrec]; abel
  have hX : X.p = g := rfl
  refine ⟨⟨g ≫ capT ≫ f₀.asHom, ?_⟩, ⟨r • (f₀.asHom ≫ cupT ≫ g), ?_⟩, ⟨f₂.asHom, ?_⟩,
    ⟨f₂.asHom, ?_⟩, Karoubi.hom_ext _ _ ?_, Karoubi.hom_ext _ _ ?_, Karoubi.hom_ext _ _ ?_,
    Karoubi.hom_ext _ _ ?_, Karoubi.hom_ext _ _ ?_⟩
  · show g ≫ (g ≫ capT ≫ f₀.asHom) ≫ f₀.asHom = g ≫ capT ≫ f₀.asHom
    simp only [Category.assoc, hff, reassoc_of% hgg]
  · show f₀.asHom ≫ (r • (f₀.asHom ≫ cupT ≫ g)) ≫ g = r • (f₀.asHom ≫ cupT ≫ g)
    simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc, reassoc_of% hff, hgg]
  · show g ≫ f₂.asHom ≫ f₂.asHom = f₂.asHom
    rw [hff₂, hgf]
  · show f₂.asHom ≫ f₂.asHom ≫ g = f₂.asHom
    rw [hfg, hff₂]
  · show (g ≫ capT ≫ f₀.asHom) ≫ (r • (f₀.asHom ≫ cupT ≫ g)) + f₂.asHom ≫ f₂.asHom = g
    rw [hff₂, Linear.comp_smul, hπι, hsum]
  · show (r • (f₀.asHom ≫ cupT ≫ g)) ≫ g ≫ capT ≫ f₀.asHom = f₀.asHom
    rw [Linear.smul_comp, hc, smul_smul, hrc, one_smul]
  · exact hff₂
  · show (r • (f₀.asHom ≫ cupT ≫ g)) ≫ f₂.asHom = 0
    rw [Linear.smul_comp, Category.assoc, horth, smul_zero]
  · show f₂.asHom ≫ g ≫ capT ≫ f₀.asHom = 0
    rw [← Category.assoc g, horth']

end Field

end TL

end Canon

end
