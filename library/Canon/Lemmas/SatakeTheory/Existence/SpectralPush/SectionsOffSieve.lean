import Canon.Lemmas.InfinityCat.BilinearDomain.EdgesIntoZero
import Canon.Lemmas.InfinityCat.CechConerveEdge
import Canon.Lemmas.InfinityCat.MarkedDescent.Restriction
import Canon.Lemmas.InfinityCat.StronglyFinal
import Canon.Lemmas.InfinityCat.TwoCells

/-!
# Sections with final values off a simplicial subset

Let `x` be a coCartesian section over a map `v : K ⟶ S` whose values are final over the base at
the last vertices of the simplices of `K` outside a simplicial subset.  Then maps into `x` are the
same as maps into its restriction to the subset: `x` is the extension by zero of that restriction
when the final objects are zero objects.

## Main results

* `SatakeTheory.isFinalOver_restriction`: the section is final over the sections on the subset.
* `SatakeTheory.hom_ext_of_isFinalOver`: maps into it are determined on the subset.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.MarkedPair

noncomputable section

namespace SatakeTheory

variable {X S K C : SSet.{u}} {q : X ⟶ S} {v : K ⟶ S}

/-- A family over a boundary extends, with a given restriction to a simplicial subset, when its
values at the last vertex off the subset are final over the base. -/
theorem exists_family_extension_of_final (i : C ⟶ K) [Mono i] {n : ℕ}
    (uC : C ⊗ (Δ[n + 1] : SSet.{u}) ⟶ X) (uK : K ⊗ (∂Δ[n + 1] : SSet.{u}) ⟶ X)
    (hagree : C ◁ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι ≫ uC = i ▷ _ ≫ uK)
    (hC : uC ≫ q = fst _ _ ≫ i ≫ v) (hK : uK ≫ q = fst _ _ ≫ v)
    (hfin : ∀ (m : ℕ) (κ : K _⦋m⦌), κ ∉ (Subcomplex.range i).obj (op ⦋m⦌) → IsFinalOver q
      (uK.app _ (K.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op κ,
        boundaryVertex n (Fin.last (n + 1))))) :
    ∃ G : K ⊗ (Δ[n + 1] : SSet.{u}) ⟶ X, G ≫ q = fst _ _ ≫ v ∧ i ▷ _ ≫ G = uC ∧
      K ◁ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι ≫ G = uK := by
  let j := (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι
  have : Mono (i ▷ (Δ[n + 1] : SSet.{u})) := (NatTrans.mono_iff_mono_app _).2 fun Δ =>
    (mono_iff_injective _).2 fun x y h => Prod.ext
      ((mono_iff_injective (i.app Δ)).1 inferInstance (congrArg Prod.fst h :))
      (congrArg Prod.snd h :)
  have : Mono (K ◁ j) := (NatTrans.mono_iff_mono_app _).2 fun Δ =>
    (mono_iff_injective _).2 fun x y h => Prod.ext (congrArg Prod.fst h :)
      ((mono_iff_injective (j.app Δ)).1 inferInstance (congrArg Prod.snd h :))
  obtain ⟨f, hf₁, hf₂⟩ := exists_map_on_union (i ▷ (Δ[n + 1] : SSet.{u})) (K ◁ j) uC uK (by
      rintro Δ ⟨c, l⟩ ⟨y, l'⟩ h
      obtain rfl : i.app Δ c = y := (congrArg Prod.fst h :)
      obtain rfl : l = j.app Δ l' := (congrArg Prod.snd h :)
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hagree Δ) ((c, l') : (C ⊗ _).obj Δ))
  let A : (K ⊗ (Δ[n + 1] : SSet.{u})).Subcomplex :=
    Subcomplex.range (i ▷ (Δ[n + 1] : SSet.{u})) ⊔ Subcomplex.range (K ◁ j)
  have hA : ∀ b : (K ⊗ (Δ[n + 1] : SSet.{u}) : SSet.{u}) _⦋0⦌, b ∈ A.obj (op ⦋0⦌) := fun b =>
    Or.inr ⟨(b.1, boundaryVertex n (stdSimplex.obj₀Equiv b.2)), Prod.ext rfl
      (Equiv.symm_apply_apply _ _)⟩
  obtain ⟨G, hGf, hGq⟩ := IsFinalOver.exists_extension (π := q) A hA f (fst _ _ ≫ v) (by
    ext Δ ⟨y, hy⟩
    rcases hy with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · exact (congrArg (q.app Δ) (hf₁ Δ c _)).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app hC Δ) c)
    · exact (congrArg (q.app Δ) (hf₂ Δ c _)).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app hK Δ) c)) (by
    rintro m ⟨κ, l⟩ - hb
    have hκ : κ ∉ (Subcomplex.range i).obj (op ⦋m + 1⦌) := fun ⟨c, hc⟩ =>
      hb (Or.inl ⟨(c, l), Prod.ext hc rfl⟩)
    have hl : Function.Surjective (stdSimplex.asOrderHom l) := by
      by_contra h
      exact hb (Or.inr ⟨(κ, ⟨l, h⟩), rfl⟩)
    have hlast : (Δ[n + 1] : SSet.{u}).map
        (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op l =
          j.app (op ⦋0⦌) (boundaryVertex n (Fin.last (n + 1))) := by
      obtain ⟨b, hb⟩ := hl (Fin.last (n + 1))
      exact stdSimplex.obj₀Equiv.injective (le_antisymm (Fin.le_last _)
        (hb.symm.le.trans ((stdSimplex.asOrderHom l).monotone (Fin.le_last b))))
    have h := hf₂ (op ⦋0⦌) (K.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op κ,
      boundaryVertex n (Fin.last (n + 1))) (hA _)
    have e : (⟨(K ⊗ (Δ[n + 1] : SSet.{u})).map
        (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op (κ, l), hA _⟩ :
          A.obj (op ⦋0⦌)) = ⟨(K ◁ j).app (op ⦋0⦌)
            (K.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op κ,
              boundaryVertex n (Fin.last (n + 1))), hA _⟩ := Subtype.ext (Prod.ext rfl hlast)
    exact ((congrArg (f.app (op ⦋0⦌)) e).trans h) ▸ hfin (m + 1) κ hκ)
  refine ⟨G, hGq, ?_, ?_⟩
  · ext Δ c
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hGf Δ) ⟨_, Or.inl ⟨c, rfl⟩⟩).trans
      (hf₁ Δ c _)
  · ext Δ c
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hGf Δ) ⟨_, Or.inr ⟨c, rfl⟩⟩).trans
      (hf₂ Δ c _)

/-- **Sections with final values off a simplicial subset** are final over the sections on it. -/
theorem isFinalOver_restriction (i : C ⟶ K) [Mono i] {x : (sectionsOver q v) _⦋0⦌}
    (hx : ∀ (m : ℕ) (κ : K _⦋m⦌), κ ∉ (Subcomplex.range i).obj (op ⦋m⦌) → IsFinalOver q
      ((sectionFamily q (fst K Δ[0] ≫ v) (stdSimplex.obj₀Equiv.symm 0)).app _
        (K.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op κ, x))) :
    IsFinalOver (restriction q i (rfl : i ≫ v = i ≫ v)) x := by
  intro n σ τ h hσ
  obtain ⟨hC, -⟩ := whiskerLeft_sectionFamily_spec τ
  obtain ⟨hK, hKe⟩ := whiskerLeft_sectionFamily_spec σ
  rw [baseAt_fst] at hC hK
  obtain ⟨G, hGq, hGC, hGK⟩ := exists_family_extension_of_final i _ _ (by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← h,
      whiskerLeft_restrict_sectionFamily (restriction_family i rfl)]) hC hK fun m κ hκ => by
      subst hσ
      exact hx m κ hκ
  obtain ⟨l, hl⟩ := exists_hom_sectionsAt (q := q) (g := fst K Δ[0] ≫ v)
    (t := stdSimplex.obj₀Equiv.symm 0) G (hGq.trans (by rw [baseAt_fst])) fun e y => by
      have := hKe e (boundaryVertex n (stdSimplex.obj₀Equiv y))
      rw [← hGK] at this
      exact (congrArg (fun t => IsCoCartesianEdge q
        (G.app (op ⦋1⦌) (e, (Δ[n + 1] : SSet.{u}).σ 0 t)))
        (stdSimplex.obj₀Equiv.symm_apply_apply y)).mp this
  refine ⟨l, sectionsAt_hom_ext ?_, sectionsAt_hom_ext ?_⟩
  · rw [MonoidalCategory.whiskerLeft_comp_assoc, hl, hGK]
  · rw [whiskerLeft_restrict_sectionFamily (restriction_family i rfl), hl, hGC]

/-- Morphisms into a vertex that is final over the base are determined by their images. -/
theorem hom_ext_of_isFinalOver {Z Y : SSet.{u}} [Quasicategory Z] [Quasicategory Y] {π : Z ⟶ Y}
    {x z : Z _⦋0⦌} (hz : IsFinalOver π z) {a b : hoObj x ⟶ hoObj z}
    (h : (hoFunctor.map π).toFunctor.map a = (hoFunctor.map π).toFunctor.map b) : a = b := by
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq a
  obtain ⟨e', rfl⟩ := TwoCells.exists_homMk_eq b
  obtain ⟨c⟩ := (TwoCells.nonempty_compStruct_iff (Edge.id (π.app _ x)) (e.map π) (e'.map π)).2
    (((congrArg (· ≫ _) (homMk_id_toTruncated _)).trans (Category.id_comp _)).trans h)
  obtain ⟨σ, hσ, -⟩ := IsFinalOver.exists_simplex (π := π) (n := 0)
    ![e.edge, e'.edge, (Edge.id x).edge] (by
      intro j k hjk
      fin_cases j <;> fin_cases k
      all_goals first
        | exact absurd hjk (by decide)
        | exact e.tgt_eq.trans e'.tgt_eq.symm
        | exact e.src_eq.trans (Edge.id x).tgt_eq.symm
        | exact e'.src_eq.trans (Edge.id x).src_eq.symm)
    (by
      refine cast (congrArg (IsFinalOver π) ?_) hz
      exact e.tgt_eq.symm.trans (congrArg (fun r => Z.map r e.edge) (congrArg Quiver.Hom.op
        (show SimplexCategory.δ (0 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last 1) by
          ext i; fin_cases i; rfl)))) c.simplex (fun i => by
      fin_cases i
      · exact c.d₀
      · exact c.d₁
      · exact c.d₂.trans (σ_naturality_apply π 0 x).symm)
  exact ((congrArg (· ≫ _) (homMk_id_toTruncated _)).trans (Category.id_comp _)).symm.trans
    ((TwoCells.nonempty_compStruct_iff (Edge.id x) e e').1 ⟨.mk σ (hσ 2) (hσ 0) (hσ 1)⟩)

end SatakeTheory
