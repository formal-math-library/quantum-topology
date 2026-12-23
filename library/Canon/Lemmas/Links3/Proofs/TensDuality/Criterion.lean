import Canon.BraidedDualizability.Base.Proofs.Bimodule
import Canon.BraidedDualizability.TensDuality
import Canon.Lemmas.Links3.Proofs.TensDuality.Labels

/-!
# Duals of tensor categories on labels

A duality between two tensor categories is an evaluation and a coevaluation of their labels that
satisfy the zigzag identities, for the reassociations and unit comparisons that products give.

* `Published3.Links.TensDuals.nonempty_tensDuality_iff`: the statement.
-/

open CategoryTheory MonoidalCategory PrTensor BraidedDualizability BraidedDualizability.TensBridge

namespace Published3.Links.TensDuals

universe w v u

variable {k : Type u} [Field k] {H : Type w} [Category.{v} H] [MonoidalCategory H]
  {L : LabelData k H} {K : LooseConstraints L.obj}

section

variable (L)

/-- An evaluation of labels, from a bimodule category over a product. -/
def evHom {C D E : TensCat k} (P : TensCat.Product C D E)
    (e : BimodCatB E (BrTensCat.vect k).toTensCat) : L.obj C ⊗ L.obj D ⟶ 𝟙_ H :=
  (L.prodIso P).hom ≫ L.hom e ≫ L.unitIso.inv

/-- A coevaluation of labels, from a bimodule category over a product. -/
def coevHom {C D E : TensCat k} (P : TensCat.Product D C E)
    (c : BimodCatB (BrTensCat.vect k).toTensCat E) : 𝟙_ H ⟶ L.obj D ⊗ L.obj C :=
  L.unitIso.hom ≫ L.hom c ≫ (L.prodIso P).inv

end

variable {C D E E' W : TensCat k} {P : TensCat.Product C D E} {P' : TensCat.Product D C E'}
  {e : BimodCatB E (BrTensCat.vect k).toTensCat} {c : BimodCatB (BrTensCat.vect k).toTensCat E'}

/-- The composite of the first zigzag, on labels. -/
theorem zigzag_eq {T : TensCat.Product C E' W} {T' : TensCat.Product E C W}
    {U : TensCat.Product C (BrTensCat.vect k).toTensCat C}
    {U' : TensCat.Product (BrTensCat.vect k).toTensCat C C} {I : BimodCatB C W} {J : BimodCatB W C}
    (hK : K.assoc C D C = reassociation L P P' T T') (hR : K.right C = rightUnit L U)
    (hL : K.left C = leftUnit L U')
    (eI : BimodCatB.ExternalProduct (BimodCatB.regular C) c U T I)
    (eJ : BimodCatB.ExternalProduct e (BimodCatB.regular C) T' U' J) :
    (K.right C).inv ≫ L.obj C ◁ coevHom L P' c ≫ (K.assoc C D C).hom ≫
      evHom L P e ▷ L.obj C ≫ (K.left C).hom = L.hom I ≫ L.hom J := by
  have h₁ := L.prodIso_natural eI
  have h₂ := L.prodIso_natural eJ
  rw [L.hom_regular, id_tensorHom] at h₁
  rw [L.hom_regular, tensorHom_id] at h₂
  rw [← Iso.inv_comp_eq] at h₁ h₂
  rw [← h₁, ← h₂, hK, hR, hL]
  simp [rightUnit, leftUnit, reassociation, coevHom, evHom]

/-- The composite of the second zigzag, on labels. -/
theorem zigzag'_eq {T : TensCat.Product D E W} {T' : TensCat.Product E' D W}
    {U : TensCat.Product D (BrTensCat.vect k).toTensCat D}
    {U' : TensCat.Product (BrTensCat.vect k).toTensCat D D} {I : BimodCatB D W} {J : BimodCatB W D}
    (hK : K.assoc D C D = reassociation L P' P T T') (hR : K.right D = rightUnit L U)
    (hL : K.left D = leftUnit L U')
    (eI : BimodCatB.ExternalProduct c (BimodCatB.regular D) U' T' I)
    (eJ : BimodCatB.ExternalProduct (BimodCatB.regular D) e T U J) :
    (K.left D).inv ≫ coevHom L P' c ▷ L.obj D ≫ (K.assoc D C D).inv ≫
      L.obj D ◁ evHom L P e ≫ (K.right D).hom = L.hom I ≫ L.hom J := by
  have h₁ := L.prodIso_natural eI
  have h₂ := L.prodIso_natural eJ
  rw [L.hom_regular, tensorHom_id] at h₁
  rw [L.hom_regular, id_tensorHom] at h₂
  rw [← Iso.inv_comp_eq] at h₁ h₂
  rw [← h₁, ← h₂, hK, hR, hL]
  simp [rightUnit, leftUnit, reassociation, coevHom, evHom]

/-- Two tensor categories are dual exactly when their labels have an evaluation and a coevaluation
that satisfy the zigzag identities. -/
theorem nonempty_tensDuality_iff (hK : IsProductConstraints L K) :
    Nonempty (TensDuality C D) ↔
      ∃ (ev : L.obj C ⊗ L.obj D ⟶ 𝟙_ H) (coev : 𝟙_ H ⟶ L.obj D ⊗ L.obj C),
        K.IsDuality ev coev := by
  constructor
  · rintro ⟨X⟩
    obtain ⟨W, T, T', U, U', I, J, Z, hT, hU, hU', ⟨eI⟩, ⟨eJ⟩, ⟨c⟩, hZ⟩ := X.zigzag
    obtain ⟨W₁, T₁, T₁', U₁, U₁', I₁, J₁, Z₁, hT₁, hU₁, hU₁', ⟨eI₁⟩, ⟨eJ₁⟩, ⟨c₁⟩, hZ₁⟩ := X.zigzag'
    refine ⟨evHom L X.prodPresentation X.ev, coevHom L X.prodPresentation' X.coev, ⟨?_, ?_⟩⟩
    · rw [zigzag_eq (hK.assoc_eq hT) (hK.right_eq hU) (hK.left_eq hU') eI eJ, ← L.hom_composite c,
        ← L.hom_regular]
      exact (L.hom_eq_iff _ _).2 hZ
    · rw [zigzag'_eq (hK.assoc_eq hT₁) (hK.right_eq hU₁) (hK.left_eq hU₁') eI₁ eJ₁,
        ← L.hom_composite c₁, ← L.hom_regular]
      exact (L.hom_eq_iff _ _).2 hZ₁
  · rintro ⟨ev, coev, h⟩
    obtain ⟨E, ⟨P⟩⟩ := exists_tensProduct C D
    obtain ⟨E', ⟨P'⟩⟩ := exists_tensProduct D C
    obtain ⟨e, he⟩ := L.hom_surjective ((L.prodIso P).inv ≫ ev ≫ L.unitIso.hom)
    obtain ⟨c, hc⟩ := L.hom_surjective (L.unitIso.inv ≫ coev ≫ (L.prodIso P').hom)
    obtain rfl : evHom L P e = ev := by simp [evHom, he]
    obtain rfl : coevHom L P' c = coev := by simp [coevHom, hc]
    obtain ⟨U, hU⟩ := exists_rightUnitProduct C
    obtain ⟨U', hU'⟩ := exists_leftUnitProduct C
    obtain ⟨V, hV⟩ := exists_rightUnitProduct D
    obtain ⟨V', hV'⟩ := exists_leftUnitProduct D
    obtain ⟨W, ⟨T⟩⟩ := exists_tensProduct C E'
    obtain ⟨T', hT⟩ := exists_isAssociatedProduct P P' T
    obtain ⟨W₁, ⟨T₁⟩⟩ := exists_tensProduct D E
    obtain ⟨T₁', hT₁⟩ := exists_isAssociatedProduct P' P T₁
    obtain ⟨I, ⟨eI⟩⟩ := exists_externalProduct (BimodCatB.regular C) c U T
    obtain ⟨J, ⟨eJ⟩⟩ := exists_externalProduct e (BimodCatB.regular C) T' U'
    obtain ⟨Z, ⟨q⟩⟩ := exists_bimodComposite I J
    obtain ⟨I₁, ⟨eI₁⟩⟩ := exists_externalProduct c (BimodCatB.regular D) V' T₁'
    obtain ⟨J₁, ⟨eJ₁⟩⟩ := exists_externalProduct (BimodCatB.regular D) e T₁ V
    obtain ⟨Z₁, ⟨q₁⟩⟩ := exists_bimodComposite I₁ J₁
    have h₁ := h.zigzag
    have h₂ := h.zigzag'
    rw [zigzag_eq (hK.assoc_eq hT) (hK.right_eq hU) (hK.left_eq hU') eI eJ, ← L.hom_composite q,
      ← L.hom_regular] at h₁
    rw [zigzag'_eq (hK.assoc_eq hT₁) (hK.right_eq hV) (hK.left_eq hV') eI₁ eJ₁,
      ← L.hom_composite q₁, ← L.hom_regular] at h₂
    exact ⟨{
      prod := E
      prodPresentation := P
      prod' := E'
      prodPresentation' := P'
      ev := e
      coev := c
      zigzag := ⟨W, T, T', U, U', I, J, Z, hT, hU, hU', ⟨eI⟩, ⟨eJ⟩, ⟨q⟩, (L.hom_eq_iff _ _).1 h₁⟩
      zigzag' := ⟨W₁, T₁, T₁', V, V', I₁, J₁, Z₁, hT₁, hV, hV', ⟨eI₁⟩, ⟨eJ₁⟩, ⟨q₁⟩,
        (L.hom_eq_iff _ _).1 h₂⟩ }⟩

end Published3.Links.TensDuals
