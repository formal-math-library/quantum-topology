import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.Tensor
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CapCup

/-!
# Associativity and units of juxtaposition

Juxtaposition of morphisms of the Temperley–Lieb category is associative and unital up to the
identifications of the numbers of points.
-/

noncomputable section

universe u

namespace Canon

open CategoryTheory

namespace PlanarMatching

variable {n m n' m' n'' m'' : ℕ}

/-- A matching read with other, equal, numbers of points. -/
def cast (hn : n = n') (hm : m = m') (D : PlanarMatching n m) : PlanarMatching n' m' :=
  hn ▸ hm ▸ D

/-- Transporting a matching along equalities of point numbers transports its pairing. -/
theorem cast_partner (hn : n = n') (hm : m = m') (D : PlanarMatching n m) (x : Fin n ⊕ Fin m) :
    (D.cast hn hm).partner (x.map (Fin.cast hn) (Fin.cast hm)) =
      (D.partner x).map (Fin.cast hn) (Fin.cast hm) := by
  subst hn hm
  simp [cast]

/-- The colour matrix of a transported matching is the reindexed colour matrix. -/
theorem colourMatrix_cast (hn : n = n') (hm : m = m') (D : PlanarMatching n m) :
    (D.cast hn hm).colourMatrix = D.colourMatrix.submatrix (fun a i => a (Fin.cast hn i))
      (fun b i => b (Fin.cast hm i)) := by
  subst hn hm
  rfl

/-- Juxtaposition of matchings is associative up to the associativity of addition. -/
theorem tensor_assoc (D : PlanarMatching n m) (E : PlanarMatching n' m')
    (F : PlanarMatching n'' m'') :
    (D.tensor (E.tensor F)).cast (add_assoc n n' n'').symm (add_assoc m m' m'').symm =
      (D.tensor E).tensor F := by
  refine PlanarMatching.ext (funext fun x => ?_)
  obtain ⟨z, rfl⟩ := (tensorEquiv (n + n') (m + m') n'' m'').surjective x
  rcases z with z | z
  · obtain ⟨w, rfl⟩ := (tensorEquiv n m n' m').surjective z
    rcases w with w | w
    · have h : ∀ v : Fin n ⊕ Fin m,
          tensorEquiv (n + n') (m + m') n'' m'' (Sum.inl (tensorEquiv n m n' m' (Sum.inl v))) =
            (tensorEquiv n m (n' + n'') (m' + m'') (Sum.inl v)).map
              (Fin.cast (add_assoc n n' n'').symm) (Fin.cast (add_assoc m m' m'').symm) := by
        rintro (i | i) <;> simp [tensorEquiv, Fin.ext_iff]
      rw [tensor_partner, Sum.map_inl, tensor_partner, Sum.map_inl, h, h,
        cast_partner, tensor_partner, Sum.map_inl]
    · have h : ∀ v : Fin n' ⊕ Fin m',
          tensorEquiv (n + n') (m + m') n'' m'' (Sum.inl (tensorEquiv n m n' m' (Sum.inr v))) =
            (tensorEquiv n m (n' + n'') (m' + m'')
              (Sum.inr (tensorEquiv n' m' n'' m'' (Sum.inl v)))).map
              (Fin.cast (add_assoc n n' n'').symm) (Fin.cast (add_assoc m m' m'').symm) := by
        rintro (i | i) <;> simp [tensorEquiv, Fin.ext_iff]
      rw [tensor_partner, Sum.map_inl, tensor_partner, Sum.map_inr, h, h,
        cast_partner, tensor_partner, Sum.map_inr, tensor_partner,
        Sum.map_inl]
  · have h : ∀ v : Fin n'' ⊕ Fin m'',
        tensorEquiv (n + n') (m + m') n'' m'' (Sum.inr v) =
          (tensorEquiv n m (n' + n'') (m' + m'')
            (Sum.inr (tensorEquiv n' m' n'' m'' (Sum.inr v)))).map
            (Fin.cast (add_assoc n n' n'').symm) (Fin.cast (add_assoc m m' m'').symm) := by
      rintro (i | i) <;> simp [tensorEquiv, Fin.ext_iff, add_assoc]
    rw [tensor_partner, Sum.map_inr, h, h, cast_partner, tensor_partner,
      Sum.map_inr, tensor_partner, Sum.map_inr]

/-- The empty matching is a left unit for juxtaposition, up to renumbering of the points. -/
theorem id_zero_tensor (D : PlanarMatching n m) :
    (PlanarMatching.id 0).tensor D = D.cast (zero_add n).symm (zero_add m).symm := by
  refine PlanarMatching.ext (funext fun x => ?_)
  obtain ⟨z, rfl⟩ := (tensorEquiv 0 0 n m).surjective x
  rcases z with (i | i) | z
  · exact i.elim0
  · exact i.elim0
  · have h : ∀ v : Fin n ⊕ Fin m, tensorEquiv 0 0 n m (Sum.inr v) =
        v.map (Fin.cast (zero_add n).symm) (Fin.cast (zero_add m).symm) := by
      rintro (i | i) <;> simp [tensorEquiv]
    rw [tensor_partner, Sum.map_inr, h, h, cast_partner]

end PlanarMatching

namespace TL

variable {R : Type u} [CommRing R] {δ : R} {n m n' m' n'' m'' : ℕ}

omit [CommRing R] in
/-- Objects with equal numbers of points are equal. -/
theorem of_congr (h : n = n') : TLCat.of δ n = TLCat.of δ n' := by
  rw [h]

/-- The morphism of a transported diagram is the conjugate by the two equality morphisms. -/
theorem diagram_cast (hn : n = n') (hm : m = m') (D : PlanarMatching n m) :
    diagram δ (D.cast hn hm) =
      eqToHom (of_congr hn.symm) ≫ diagram δ D ≫ eqToHom (of_congr hm) := by
  subst hn hm
  simp [PlanarMatching.cast]

/-- Juxtaposition of morphisms is associative up to equality morphisms. -/
theorem tensorHom_assoc (f : TLCat.of δ n ⟶ TLCat.of δ m) (g : TLCat.of δ n' ⟶ TLCat.of δ m')
    (h : TLCat.of δ n'' ⟶ TLCat.of δ m'') :
    tensorHom δ (tensorHom δ f g) h =
      eqToHom (of_congr (add_assoc n n' n'')) ≫ tensorHom δ f (tensorHom δ g h) ≫
        eqToHom (of_congr (add_assoc m m' m'').symm) := by
  induction f using hom_induction with
  | h0 => simp [zero_tensorHom]
  | hadd f f' h₁ h₂ => simp [add_tensorHom, h₁, h₂]
  | hsingle D a =>
    simp only [smul_tensorHom, Linear.smul_comp, Linear.comp_smul]
    congr 1
    induction g using hom_induction with
    | h0 => simp [zero_tensorHom, tensorHom_zero]
    | hadd g g' h₁ h₂ => simp [add_tensorHom, tensorHom_add, h₁, h₂, -tensorHom_diagram]
    | hsingle E b =>
      simp only [smul_tensorHom, tensorHom_smul, Linear.smul_comp, Linear.comp_smul]
      congr 1
      induction h using hom_induction with
      | h0 => simp [tensorHom_zero]
      | hadd h h' h₁ h₂ => simp [tensorHom_add, h₁, h₂, -tensorHom_diagram]
      | hsingle F c =>
        simp only [tensorHom_smul, Linear.smul_comp, Linear.comp_smul, tensorHom_diagram,
          ← PlanarMatching.tensor_assoc, diagram_cast]

/-- The identity of zero points is a right unit for juxtaposition. -/
theorem tensorHom_id_zero (f : TLCat.of δ n ⟶ TLCat.of δ m) :
    tensorHom δ f (𝟙 (TLCat.of δ 0)) = f := by
  rw [tensorHom_eq]
  refine LinearMap.congr_fun (f := tensorHomBilin.flip (𝟙 (TLCat.of δ 0))) (g := LinearMap.id)
    (hom_ext fun D => ?_) f
  rw [LinearMap.flip_apply, ← diagram_id, tensorHomBilin_diagram, PlanarMatching.tensor_id_zero]
  rfl

/-- The identity of zero points is a left unit for juxtaposition, up to equality morphisms. -/
theorem id_zero_tensorHom (f : TLCat.of δ n ⟶ TLCat.of δ m) :
    tensorHom δ (𝟙 (TLCat.of δ 0)) f =
      eqToHom (of_congr (zero_add n)) ≫ f ≫ eqToHom (of_congr (zero_add m).symm) := by
  induction f using hom_induction with
  | h0 => simp [tensorHom_zero]
  | hadd f f' h₁ h₂ => simp [tensorHom_add, h₁, h₂]
  | hsingle D a =>
    simp only [tensorHom_smul, Linear.smul_comp, Linear.comp_smul]
    congr 1
    rw [← diagram_id, tensorHom_diagram, PlanarMatching.id_zero_tensor, diagram_cast]

/-- A juxtaposition is the left factor beside an identity followed by an identity beside the right
factor. -/
theorem tensorHom_eq_comp (f : TLCat.of δ n ⟶ TLCat.of δ m)
    (g : TLCat.of δ n' ⟶ TLCat.of δ m') :
    tensorHom δ f g = tensorHom δ f (𝟙 _) ≫ tensorHom δ (𝟙 _) g := by
  rw [tensorHom_comp, Category.comp_id, Category.id_comp]

end TL

end Canon
