import Canon.Lemmas.ClassicalLanglands.Picard.Functor.DegreeIdempotents
import Canon.Lemmas.LanglandsStatement.RankOne.DegreeClassPoint
import Canon.Lemmas.MainEquivalence.DeepBundles.UniversalBundle
import Canon.Lemmas.MainEquivalence.Push.TypeMaps
import Canon.Lemmas.SatakeTheory.Tori.Modification.CharacterLines
import Canon.Lemmas.StatementNotions.InducedBundle.AssociatedBundle
import Canon.MainEquivalence.LinePush

/-!
# The degrees of the type of a pushed bundle

Let a cocharacter `l` contract a group trivially, and let `V₀` be the push of a torsor `V` along a
section of a line `L`. The line of a character `χ` for `V₀` is that for `V` times the power of `L`
with the exponent `⟨l, χ⟩`. So the degree for `V` is that for `V₀` minus `⟨l, χ⟩` times that of `L`.

## Main results

* `MainEquivalence.exists_hasFibreDegree`: lines on curves have degrees.
* `MainEquivalence.along_lineClassAlong_of_pushMap`: the lines of characters for pushes.
* `MainEquivalence.hasFibreDegree_of_pushMap`: their degrees, for a torus.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsTheory.BunPicard LanglandsStatement
open AlgebraicGeometry.Autoduality (IsDegreeClass)
open ClassicalLanglands.Picard (specOver specOverMap TwoChartCover)
open scoped MonObj TensorProduct
open SatakeTheory.Tori (lineClassAlong lineClassAlong_mul lineClassAlong_of_equivariant power)

namespace MainEquivalence

section Degree

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- A line on a curve has a degree. -/
theorem exists_hasFibreDegree {L : (X ⊗ specOver k k).left.Modules} (hL : L.IsInvertible) :
    ∃ d, HasFibreDegree L d := by
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  obtain ⟨n, e, d, he, h⟩ := C.exists_degree_idempotents (R := k) ⟨L, hL⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (he.complete.trans_ne one_ne_zero)
  have h₁ := h i k (.id k k) ((IsIdempotentElem.iff_eq_zero_or_one.1 (he.idem i)).resolve_left hi)
  have h₂ : IsDegreeClass (Scheme.LineClass.along (X ◁ specOverMap (.id k k))
    (Scheme.LineClass.mk L hL)) (d i) := ⟨_, hL.pullback _, rfl, h₁⟩
  rw [Picard.specOverMap_id, MonoidalCategory.whiskerLeft_id] at h₂
  exact ⟨d i, h₂.hasFibreDegree (Scheme.LineClass.pullback_id _).symm⟩

/-- The degree of a line on a curve is its degree on the fibres. -/
theorem hasFibreDegree_of_hasLineDegree {L : (X ⊗ specOver k k).left.Modules} {d : ℤ}
    (h : L.HasLineDegree (snd X (specOver k k)).left d) : HasFibreDegree L d := by
  obtain ⟨-, -, hL, -⟩ := id h
  obtain ⟨e, he⟩ := exists_hasFibreDegree hL
  have h₁ := he k _ (𝟙 (specOver k k))
  rw [MonoidalCategory.whiskerLeft_id] at h₁
  obtain rfl := Scheme.Modules.HasLineDegree.eq hL h
    (h₁.of_iso ((Scheme.Modules.pullbackId _).app L))
  exact he

end Degree

/-- Homomorphisms of groups of maps of Hopf algebras compose. -/
theorem groupMap_comp {k A B C : Type u} [Field k] [CommRing A] [HopfAlgebra k A] [CommRing B]
    [HopfAlgebra k B] [CommRing C] [HopfAlgebra k C] (f : A →ₐc[k] B) (g : B →ₐc[k] C) :
    groupMap g ≫ groupMap f = groupMap (g.comp f) :=
  (algHomEquivSpec_comp _ _).symm

section Character

variable {k Λ : Type u} [Field k] [AddCommGroup Λ]

variable (k) in
/-- A character of a torus, as a homomorphism to the multiplicative group. -/
abbrev characterMap (χ : Λ) :
    (Spec (.of (AddMonoidAlgebra k Λ))).asOver (Spec (CommRingCat.of k)) ⟶ lineUnits k :=
  groupMap (AddMonoidAlgebra.mapDomainBialgHom k (zmultiplesHom Λ χ))

variable (k) in
/-- The representation of a character is the restriction of that of weight one. -/
theorem restrict_character (χ : Λ) : (FDComod.character k (1 : ℤ)).restrict
    (AddMonoidAlgebra.mapDomainBialgHom k (zmultiplesHom Λ χ)).toCoalgHom =
      FDComod.character k χ := by
  have h : (AddMonoidAlgebra.mapDomainBialgHom k
      (zmultiplesHom Λ χ)).toCoalgHom.toLinearMap.lTensor k ∘ₗ
        (TensorProduct.mk k k (AddMonoidAlgebra k ℤ)).flip (AddMonoidAlgebra.single 1 1) =
      (TensorProduct.mk k k (AddMonoidAlgebra k Λ)).flip (AddMonoidAlgebra.single χ 1) :=
    LinearMap.ext_ring (congrArg ((1 : k) ⊗ₜ[k] ·)
      ((AddMonoidAlgebra.mapDomainBialgHom_single _ _ _).trans
        (congrArg (AddMonoidAlgebra.single · 1) (one_zsmul χ))))
  simp only [FDComod.restrict, FDComod.character]
  congr 2

variable {Y : Over (Spec (CommRingCat.of k))}

/-- The line of a character. -/
theorem nonempty_characterLine_iso
    (E : SchemeTorsor ((Spec (.of (AddMonoidAlgebra k Λ))).asOver (Spec (CommRingCat.of k))) Y)
    (χ : Λ) : Nonempty ((inducedAlong (characterMap k χ) E).characterLine ≅
      E.associatedBundle (FDComod.character k χ)) := by
  rw [← restrict_character k χ]
  exact StatementNotions.nonempty_associatedBundle_inducedAlong _ E _

end Character

section Push

variable {k : Type u} [Field k] {M Y Y₀ : Over (Spec (CommRingCat.of k))} [GrpObj M]
  {c' : Contraction M} {L : SchemeTorsor (lineUnits k) Y} {s : SectionOfLine L}
  {V : SchemeTorsor M Y} {V₀ : SchemeTorsor M Y₀} {q : Y ⟶ Y₀}

/-- **The lines of the type of a push**: the line of a character `ν` changes by a power of the line
of the section. -/
theorem along_lineClassAlong_of_pushMap (hc' : c'.act = snd _ _) (m : PushMap c' s V q V₀)
    (ν : M ⟶ lineUnits k) [IsMonHom ν] {n : ℤ} (hn : c'.cocharacter ≫ ν = power k n) :
    Scheme.LineClass.along q (lineClassAlong ν V₀) =
      lineClassAlong ν V * Scheme.LineClass.mk _ L.isInvertible_characterLine ^ n := by
  have := c'.isMonHom
  have := SatakeTheory.MainEquivalence.isMonHom_centralMul (c'.isCentralPoint hc')
  have hm := m.act_hom.trans (congrArg (fun κ => lift (fst _ _ ≫ m.hom) κ ≫ V₀.act)
    (pushCocycle_eq_centralMul hc' s V))
  let ω := SatakeTheory.MainEquivalence.centralMul c'.cocharacter ≫ ν
  obtain ⟨θ, ⟨-, h₂, h₃⟩, -⟩ := SchemeTorsor.existsUnique_induced_desc ω
    (toInducedAlong ω (V.prod L)) (toInducedAlong_proj _ _) (act_toInducedAlong _ _) (q := q)
    (F := inducedAlong ν V₀) (m.hom ≫ toInducedAlong ν V₀) (by simp [m.hom_proj]) (by
      rw [reassoc_of% hm, act_toInducedAlong, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc,
        Category.assoc, Category.assoc])
  have h := SatakeTheory.Tori.mk_characterLine_of_mapOver
    ⟨θ, SchemeTorsor.isPullback_of_equivariant θ h₂ h₃, h₃⟩
  have e : (fst M (lineUnits k) ≫ ν) * (snd M (lineUnits k) ≫ c'.cocharacter ≫ ν) = ω := by
    rw [← Category.assoc (snd _ _), ← MonObj.mul_comp]
    rfl
  refine h.symm.trans ((lineClassAlong_mul e _).trans (congrArg₂ _
    (lineClassAlong_of_equivariant rfl rfl (V.act_prodFst L)) ?_))
  refine (lineClassAlong_of_equivariant (χ := power k n) (congrArg (_ ≫ ·) hn.symm)
    (V.isPullback_prodFst L).w.symm (V.act_prodSnd L)).trans ?_
  exact SatakeTheory.Tori.lineClassAlong_power L n

end Push

section Torus

variable {k Λ : Type u} [Field k] [AddCommGroup Λ]

/-- The composite of a cocharacter and a character of a torus. -/
theorem groupMap_comp_characterMap (l : Λ →+ ℤ) (χ : Λ) :
    groupMap (AddMonoidAlgebra.mapDomainBialgHom k l) ≫ characterMap k χ = power k (l χ) := by
  rw [characterMap, groupMap_comp, ← AddMonoidAlgebra.mapDomainBialgHom_comp]
  have h : l.comp (zmultiplesHom Λ χ) = zmultiplesHom ℤ (l χ) := AddMonoidHom.ext_int (by simp)
  rw [h]
  rfl

variable [IsAlgClosed k] {X S S₀ : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {c' : Contraction ((Spec (.of (AddMonoidAlgebra k Λ))).asOver (Spec (CommRingCat.of k)))}
  {L : SchemeTorsor (lineUnits k) (X ⊗ S)} {s : SectionOfLine L}
  {V : SchemeTorsor ((Spec (.of (AddMonoidAlgebra k Λ))).asOver (Spec (CommRingCat.of k))) (X ⊗ S)}
  {V₀ : SchemeTorsor ((Spec (.of (AddMonoidAlgebra k Λ))).asOver (Spec (CommRingCat.of k)))
    (X ⊗ S₀)} {f : S ⟶ S₀}

/-- **The degrees of the type of a push.** -/
theorem hasFibreDegree_of_pushMap (hc' : c'.act = snd _ _) {l : Λ →+ ℤ}
    (hl : c'.cocharacter = groupMap (AddMonoidAlgebra.mapDomainBialgHom k l))
    (m : PushMap c' s V (X ◁ f) V₀) {χ : Λ} {e d : ℤ}
    (he : HasFibreDegree (V₀.associatedBundle (FDComod.character k χ)) e)
    (hd : HasFibreDegree L.characterLine d) :
    HasFibreDegree (V.associatedBundle (FDComod.character k χ)) (e - l χ * d) := by
  obtain ⟨i⟩ := nonempty_characterLine_iso V₀ χ
  obtain ⟨j⟩ := nonempty_characterLine_iso V χ
  have h := along_lineClassAlong_of_pushMap hc' m (characterMap k χ)
    ((congrArg (· ≫ _) hl).trans (groupMap_comp_characterMap l χ))
  have h₀ : IsDegreeClass (lineClassAlong (characterMap k χ) V₀) e := ⟨_, _, rfl, he.of_iso i.symm⟩
  have hL : IsDegreeClass (Scheme.LineClass.mk _ L.isInvertible_characterLine) d := ⟨_, _, rfl, hd⟩
  have h₁ := (h₀.along f).mul (hL.zpow (l χ)).inv
  rw [h, mul_inv_cancel_right, ← sub_eq_add_neg] at h₁
  exact (h₁.hasFibreDegree rfl).of_iso j

end Torus

end MainEquivalence

end
