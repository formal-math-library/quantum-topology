/-
Locally finitely presentable categories over the zero ring.
-/
import Canon.Lemmas.PrOperad.LFP
import Canon.Lemmas.PrOperad.ZeroRingMonoidal
import Canon.PrTensor.LFPOperad

/-!
# The locally finitely presentable categories over the zero ring

Over the zero ring every category of `PrTensor.PrOp k` is equivalent to the category with one
object and one morphism, so it is locally finitely presentable and all of its objects are compact.

* `PrTensor.PrOp.mem_LFPOp_zeroRing`: every simplex of `PrOp k` lies in `LFPOp k`;
* `PrTensor.LFPOp.isCoCartesianEdge_proj_zeroRing`, `PrTensor.LFPOp.extendsFromVertices_fibre`,
  `PrTensor.LFPOp.isSymmetricMonoidal_proj_zeroRing`: `LFPOp k` is symmetric monoidal there.
-/

universe w

open CategoryTheory CategoryTheory.Limits Simplicial Opposite InfinityCat MonoidalCategory
open SSet CartesianMonoidalCategory

noncomputable section

namespace PrTensor

variable {k : Type w} [CommRing k] [Subsingleton k]

namespace PrOp

/-- Over the zero ring every object is compact: it is initial. -/
theorem isFinitelyPresentable_zeroRing (C : Pr.{w, w, w+1} k) (x : C.carrier) :
    IsFinitelyPresentable.{w} x := by
  have := Fam.subsingleton_carrier_hom C
  have := Cardinal.fact_isRegular_aleph0.{w}
  have hK : HasCardinalLT (Arrow (Discrete PEmpty.{1})) Cardinal.aleph0.{w} := by
    have : IsEmpty (Arrow (Discrete PEmpty.{1})) := ⟨fun f => f.left.as.elim⟩
    exact (hasCardinalLT_aleph0_iff _).2 inferInstance
  have : ∀ j : Discrete PEmpty.{1},
      IsCardinalPresentable ((Functor.empty.{0} C.carrier).obj j) Cardinal.aleph0.{w} :=
    fun j => j.as.elim
  exact isCardinalPresentable_of_isColimit' (asEmptyCocone x)
    (IsInitial.ofUniqueHom (fun _ => 0) fun _ _ => Subsingleton.elim _ _) Cardinal.aleph0 hK

/-- Over the zero ring every category is equivalent to that of the modules, so it is locally
finitely presentable. -/
theorem isLocallyFinitelyPresentable_zeroRing (C : Pr.{w, w, w+1} k) :
    IsLocallyFinitelyPresentable.{w} C.carrier := by
  have := Fam.subsingleton_carrier_hom C
  obtain ⟨x⟩ := Fam.nonempty_carrier C
  have hM : ∀ a b : ModuleCat.{w} k, Subsingleton (a ⟶ b) := fun a b =>
    ⟨fun f g => by
      rw [← one_smul k f, ← one_smul k g, Subsingleton.elim (1 : k) 0, zero_smul, zero_smul]⟩
  let F : ModuleCat.{w} k ⥤ C.carrier :=
    { obj := fun _ => x
      map := fun _ => 𝟙 x }
  have : F.IsEquivalence :=
    { faithful := ⟨fun {_ _} _ _ _ => Subsingleton.elim _ _⟩
      full := ⟨fun {_ _} f => ⟨0, Subsingleton.elim _ _⟩⟩
      essSurj := ⟨fun y => ⟨ModuleCat.of k PUnit.{w + 1},
        ⟨⟨0, 0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩⟩⟩ }
  have := PrTensor.isLocallyFinitelyPresentable_moduleCat.{w} k
  have := Cardinal.fact_isRegular_aleph0.{w}
  exact F.asEquivalence.isCardinalLocallyPresentable Cardinal.aleph0.{w}

/-- Over the zero ring every simplex of `PrOp k` lies in `LFPOp k`. -/
theorem mem_LFPOp_zeroRing {d : SimplexCategoryᵒᵖ} (s : (PrOp.{w} k).obj d) :
    s ∈ (LFPOp.{w} k).obj d :=
  ⟨fun _ _ => isLocallyFinitelyPresentable_zeroRing _,
    fun _ _ _ _ => isFinitelyPresentable_zeroRing _ _⟩

end PrOp

namespace LFPOp

/-- A map to `PrOp k` is one to `LFPOp k`. -/
theorem range_le_zeroRing {K : SSet.{w + 2}} (F : K ⟶ PrOp.{w} k) :
    Subcomplex.range F ≤ LFPOp.{w} k :=
  fun _ _ _ => PrOp.mem_LFPOp_zeroRing _

/-- Every edge is coCartesian over pointed finite sets. -/
theorem isCoCartesianEdge_proj_zeroRing (e : (LFPOp.{w} k : SSet.{w + 2}) _⦋1⦌) :
    IsCoCartesianEdge ((LFPOp.{w} k).ι ≫ PrOp.proj k) e := by
  intro n σ₀ τ h₀ he
  obtain ⟨σ, h₁, h₂⟩ := PrOp.isCoCartesianEdge_proj e.1 n (σ₀ ≫ (LFPOp.{w} k).ι) τ
    ((Category.assoc _ _ _).trans h₀) (congrArg Subtype.val he)
  refine ⟨Subcomplex.lift σ (range_le_zeroRing σ), ?_, ?_⟩
  · rw [← cancel_mono (LFPOp.{w} k).ι, Category.assoc, Subcomplex.lift_ι, h₁]
  · rw [Subcomplex.lift_ι_assoc, h₂]

/-- Maps extend along maps bijective on vertices, over pointed finite sets. -/
theorem exists_lift_zeroRing {K L : SSet.{w + 2}} (i : K ⟶ L)
    (hi₀ : Function.Bijective (i.app (op ⦋0⦌))) (hi₁ : Function.Injective (i.app (op ⦋1⦌)))
    (σ : K ⟶ (LFPOp.{w} k : SSet.{w + 2})) (τ : L ⟶ NFin.{w + 2})
    (hσ : σ ≫ (LFPOp.{w} k).ι ≫ PrOp.proj k = i ≫ τ) :
    ∃ F : L ⟶ (LFPOp.{w} k : SSet.{w + 2}),
      i ≫ F = σ ∧ F ≫ (LFPOp.{w} k).ι ≫ PrOp.proj k = τ := by
  obtain ⟨F, h₁, h₂⟩ := PrOp.exists_lift i hi₀ hi₁ (σ ≫ (LFPOp.{w} k).ι) τ
    ((Category.assoc _ _ _).trans hσ)
  refine ⟨Subcomplex.lift F (range_le_zeroRing F), ?_, ?_⟩
  · rw [← cancel_mono (LFPOp.{w} k).ι, Category.assoc, Subcomplex.lift_ι, h₁]
  · rw [Subcomplex.lift_ι_assoc, h₂]

/-- Maps into a fibre extend from the vertices. -/
theorem extendsFromVertices_fibre (n : ℕ) : ExtendsFromVertices
    ((fibre ((LFPOp.{w} k).ι ≫ PrOp.proj k) (NFin.pt n) : SSet.{w + 2})) := by
  intro K L i _ hi σ
  obtain ⟨F, hF, hτ⟩ := exists_lift_zeroRing i hi (PrOp.injective_app i _)
    (σ ≫ (fibre ((LFPOp.{w} k).ι ≫ PrOp.proj k) (NFin.pt n)).ι) (SSet.const (NFin.pt n))
    (by rw [Category.assoc, fibre_ι_comp, comp_const, comp_const])
  refine ⟨Subcomplex.lift F (range_le_fibre _ _ _ hτ), ?_⟩
  rw [← cancel_mono (fibre ((LFPOp.{w} k).ι ≫ PrOp.proj k) (NFin.pt n)).ι, Category.assoc,
    Subcomplex.lift_ι, hF]

/-- Over the zero ring `LFPOp k` is a symmetric monoidal ∞-category. -/
theorem isSymmetricMonoidal_proj_zeroRing :
    IsSymmetricMonoidal ((LFPOp.{w} k).ι ≫ PrOp.proj k) where
  isCoCartesianFibration := by
    refine ⟨?_, fun x f hf => ?_⟩
    · have : Quasicategory (LFPOp.{w} k : SSet.{w + 2}) :=
        ⟨fun n i σ₀ h0 hn => by
          obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling' (σ₀ ≫ (LFPOp.{w} k).ι) h0 hn
          exact ⟨Subcomplex.lift σ (range_le_zeroRing σ), by
            rw [← cancel_mono (LFPOp.{w} k).ι, Category.assoc, Subcomplex.lift_ι, hσ]⟩⟩
      exact InfinityCat.innerFibration_of_quasicategory_nerve (D := FinPtd.{w + 2}) _
    · obtain ⟨e, he₁, he₂, -⟩ :=
        (PrOp.isSymmetricMonoidal_proj_zeroRing (k := k)).isCoCartesianFibration.2 x.1 f hf
      exact ⟨⟨e, PrOp.mem_LFPOp_zeroRing e⟩, Subtype.ext he₁, he₂,
        isCoCartesianEdge_proj_zeroRing _⟩
  segal n := by
    let z : ∀ m, (fibre ((LFPOp.{w} k).ι ≫ PrOp.proj k) (NFin.pt m) : SSet.{w + 2}) _⦋0⦌ :=
      fun m => ⟨⟨_, PrOp.mem_LFPOp_zeroRing _⟩, (vertex_mem_fibre_iff _ _ _).2
        ((vertex_mem_fibre_iff _ _ _).1 (PrOp.zeroFam_mem_fibre (k := k) m))⟩
    refine ⟨fun _ => SSet.const (z 1), fun i => ?_, (extendsFromVertices_fibre n).isEquivalence
      (ExtendsFromVertices.pi _ fun _ => extendsFromVertices_fibre 1) (z n) _⟩
    let X : SSet.{w + 2} := fibre ((LFPOp.{w} k).ι ≫ PrOp.proj k) (NFin.pt n)
    have := ExtendsFromVertices.mono_ends X
    have hσ := ExtendsFromVertices.pair_comp_eq ((LFPOp.{w} k).ι ≫ PrOp.proj k)
      (fibre ((LFPOp.{w} k).ι ≫ PrOp.proj k) (NFin.pt n)).ι (SSet.const (z 1).1)
      (SSet.yonedaEquiv.symm (NFin.rho.{w + 2} n i).edge)
      ((fibre_ι_comp _ (NFin.pt n)).trans (congrArg SSet.const ?_))
      ((const_comp (g := (LFPOp.{w} k).ι ≫ PrOp.proj k) (z 1).1).trans (congrArg SSet.const ?_))
    rotate_left
    · exact ((PrOp.edgeOfSimplex_src _).trans (NFin.rho.{w + 2} n i).src_eq).symm
    · exact ((vertex_mem_fibre_iff _ _ _).1 (z 1).2).trans
        ((NFin.rho.{w + 2} n i).tgt_eq.symm.trans (PrOp.edgeOfSimplex_tgt _).symm)
    obtain ⟨h, hh, hp⟩ := exists_lift_zeroRing (ExtendsFromVertices.ends X)
      (ExtendsFromVertices.bijective_ends X) (PrOp.injective_app _ _)
      (ExtendsFromVertices.pair (fibre ((LFPOp.{w} k).ι ≫ PrOp.proj k) (NFin.pt n)).ι
        (SSet.const (z 1).1))
      (snd X Δ[1] ≫ SSet.yonedaEquiv.symm (NFin.rho.{w + 2} n i).edge) hσ
    refine ⟨h, ⟨hp, fun _ => isCoCartesianEdge_proj_zeroRing _⟩, ?_, ?_⟩
    · rw [ExtendsFromVertices.ι₀_eq, Category.assoc, hh]
      rfl
    · rw [ExtendsFromVertices.ι₁_eq, Category.assoc, hh, const_comp]
      rfl

end LFPOp

end PrTensor

end
