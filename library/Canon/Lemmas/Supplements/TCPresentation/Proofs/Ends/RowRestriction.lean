/-
Restriction of the algebras of a row along maps of shapes.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.Existence
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.SegalRows
import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.AlgebraEnds

/-!
# Restriction of the algebras of a row

The algebras of a row restrict along maps of shapes, and these restrictions commute with the maps
between the rows.  Restriction along two monomorphisms with disjoint images is an inner fibration.

## Main definitions and results

* `Supplements.rowAlgRestrict`: the restriction along a map of shapes.
* `Supplements.rowAlgRestrict_shift`: it commutes with the maps between the rows.
* `Supplements.innerFibration_lift_rowAlgRestrict`: restriction to two disjoint ends.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite InfinityCat HigherCat HigherCat.Bridge
open CartesianMonoidalCategory (fst snd lift)
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

noncomputable section

namespace Supplements

section Sections

variable {P Q K V S : SSet.{u}} {q : V ⟶ S} {v : K ⟶ S} {u₁ : P ⟶ S} {u₂ : Q ⟶ S}

/-- A restriction of sections with given vertices sends these to the given vertices. -/
theorem pre_app_mem_of_restrict {i : P ⟶ K} {C₀ : Set (((ihom K).obj V) _⦋0⦌)}
    {A₀ : Set (((ihom P).obj V) _⦋0⦌)}
    {r : (fullSections q v C₀ : SSet.{u}) ⟶ (fullSections q u₁ A₀ : SSet.{u})}
    (hr : r ≫ (fullSections q u₁ A₀).ι = (fullSections q v C₀).ι ≫ (MonoidalClosed.pre i).app V)
    (s : ((ihom K).obj V) _⦋0⦌) (hs : s ∈ C₀) (hv : (sections q v).obj (op ⦋0⦌) s) :
    ((MonoidalClosed.pre i).app V).app _ s ∈ A₀ := by
  let z : (fullSections q v C₀ : SSet.{u}) _⦋0⦌ := ⟨s, hv, (vertex_mem_fullSubcomplex_iff _).2 hs⟩
  have := (vertex_mem_fullSubcomplex_iff _).1 (r.app _ z).2.2
  exact congrArg (fun φ : (fullSections q v C₀ : SSet.{u}) ⟶ (ihom P).obj V => φ.app _ z) hr ▸ this

/-- Restriction of sections with given vertices to two disjoint parts is an inner fibration. -/
theorem innerFibration_lift_of_restrict [InnerFibration q] {i : P ⟶ K} {j : Q ⟶ K} [Mono i] [Mono j]
    (hdisj : ∀ (d : SimplexCategoryᵒᵖ) (x : P.obj d) (y : Q.obj d), i.app d x ≠ j.app d y)
    (h₁ : i ≫ v = u₁) (h₂ : j ≫ v = u₂) {C : ((ihom K).obj V).Subcomplex}
    {A : ((ihom P).obj V).Subcomplex} {B : ((ihom Q).obj V).Subcomplex}
    {C₀ : Set (((ihom K).obj V) _⦋0⦌)} {A₀ : Set (((ihom P).obj V) _⦋0⦌)}
    {B₀ : Set (((ihom Q).obj V) _⦋0⦌)} (hC : C = fullSections q v C₀)
    (hA : A = fullSections q u₁ A₀) (hB : B = fullSections q u₂ B₀)
    {r : (C : SSet.{u}) ⟶ (A : SSet.{u})} {s : (C : SSet.{u}) ⟶ (B : SSet.{u})}
    (hr : r ≫ A.ι = C.ι ≫ (MonoidalClosed.pre i).app V)
    (hs : s ≫ B.ι = C.ι ≫ (MonoidalClosed.pre j).app V) : InnerFibration (lift r s) := by
  subst hC hA hB
  have := FieldTheoryResults.DefectTriple.innerFibration_restrictPair (q := q) (v := v) i j hdisj h₁ h₂
    (pre_app_mem_of_restrict hr) (pre_app_mem_of_restrict hs)
  convert this using 2
  · exact (cancel_mono (Subcomplex.ι _)).1 (hr.trans (SectionKan.restrict_ι i h₁ _).symm)
  · exact (cancel_mono (Subcomplex.ι _)).1 (hs.trans (SectionKan.restrict_ι j h₂ _).symm)

end Sections

variable {n m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}} (k : SegalGamma)
  (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal (π.app l))
  (hdeg : ∀ (l : Fin m → SimplexCategory) (e : (𝒱.obj (op (zeroIndex m))) _⦋1⦌),
    IsCoCartesianEdge (π.app (op (zeroIndex m))) e →
      IsCoCartesianEdge (π.app (op l)) ((𝒱.map (toZero l).op).app _ e))
  (hn : 1 ≤ n) (hgood : ∀ (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
    IsDeltaOfSymmetric (π.app (op (zeroIndex m))) r → HasGoodRelativeTensorProducts r)
  {I J : Fin n → SimplexCategory} (l : Fin m → SimplexCategory)

include hπ hdeg hn hgood in
/-- The restriction of an algebra of a row is one. -/
theorem pre_app_mem_rowAlg (f : I ⟶ J) {Δ : SimplexCategoryᵒᵖ}
    {x : ((ihom (NDelta.over.{u} J)).obj (deltaPower (π.app (op l)) n k : SSet.{u})).obj Δ}
    (hx : x ∈ (rowAlg π n k J l).obj Δ) :
    ((MonoidalClosed.pre ((NDelta.overFunctor.{u} n).map f)).app _).app Δ x ∈
      (rowAlg π n k I l).obj Δ := by
  obtain ⟨y, hy, e⟩ := image_rowImage_restrict_le hπ hdeg hn hgood k f l Δ
    ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  exact rowIncl_injective π k I l Δ (e.trans (pre_app_ihom_map _ _ x)) ▸ hy

/-- The restriction of the algebras of a row along a map of shapes. -/
def rowAlgRestrict (f : I ⟶ J) :
    (rowAlg π n k J l : SSet.{u}) ⟶ (rowAlg π n k I l : SSet.{u}) :=
  Subcomplex.lift ((rowAlg π n k J l).ι ≫
    (MonoidalClosed.pre ((NDelta.overFunctor.{u} n).map f)).app _) (by
      rintro Δ _ ⟨x, rfl⟩
      exact pre_app_mem_rowAlg k hπ hdeg hn hgood l f x.2)

/-- Restriction of algebras is restriction of maps. -/
theorem rowAlgRestrict_ι (f : I ⟶ J) :
    rowAlgRestrict k hπ hdeg hn hgood l f ≫ (rowAlg π n k I l).ι = (rowAlg π n k J l).ι ≫
      (MonoidalClosed.pre ((NDelta.overFunctor.{u} n).map f)).app _ :=
  Subcomplex.lift_ι _ _

/-- Restriction of algebras is restriction of maps, inside all maps. -/
theorem rowAlgRestrict_incl (f : I ⟶ J) :
    rowAlgRestrict k hπ hdeg hn hgood l f ≫ rowAlgIncl π k I l = rowAlgIncl π k J l ≫
      (MonoidalClosed.pre ((NDelta.overFunctor.{u} n).map f)).app (rowBase 𝒱 n k l) := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ rowIncl π n k I l)
    (rowAlgRestrict_ι k hπ hdeg hn hgood l f)).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  exact congrArg ((rowAlg π n k J l).ι ≫ ·) ((MonoidalClosed.pre _).naturality _).symm

/-- Restriction of algebras commutes with the maps of rows. -/
theorem rowAlgRestrict_shift {l' : Fin m → SimplexCategory} (f : I ⟶ J) (w : l ⟶ l') :
    rowAlgRestrict k hπ hdeg hn hgood l' f ≫ rowAlgShift k I hπ hdeg w =
      rowAlgShift k J hπ hdeg w ≫ rowAlgRestrict k hπ hdeg hn hgood l f := by
  have : Mono (rowAlgIncl π k I l) := mono_comp _ _
  refine (cancel_mono (rowAlgIncl π k I l)).1 ?_
  let R := (ihom (gammaUnder.{u}.obj (op k))).map (𝒱.map w.op) ▷ NDelta.{u} n
  refine ((Category.assoc _ _ _).trans (congrArg _ (rowAlgShift_incl k I hπ hdeg w))).trans
    (Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg _ (rowAlgRestrict_incl k hπ hdeg hn hgood l f))).symm)
  refine ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (rowAlgRestrict_incl k hπ hdeg hn hgood l' f))).trans
      (Eq.trans ?_ ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) (rowAlgShift_incl k J hπ hdeg w))).symm)
  exact (Category.assoc _ _ _).trans ((congrArg (rowAlgIncl π k J l' ≫ ·)
    ((MonoidalClosed.pre ((NDelta.overFunctor.{u} n).map f)).naturality R).symm).trans
      (Category.assoc _ _ _).symm)

/-- Restriction of algebras along an identity. -/
theorem rowAlgRestrict_id : rowAlgRestrict k hπ hdeg hn hgood l (𝟙 I) = 𝟙 _ := by
  refine (cancel_mono (rowAlg π n k I l).ι).1 ((rowAlgRestrict_ι k hπ hdeg hn hgood l _).trans ?_)
  refine Eq.trans ?_ ((Category.comp_id _).trans (Category.id_comp _).symm)
  refine congrArg (Subcomplex.ι _ ≫ ·) ((congrArg
    (fun F : NDelta.over.{u} I ⟶ NDelta.over.{u} I => (MonoidalClosed.pre F).app _)
    (show _ = 𝟙 _ from (NDelta.overFunctor.{u} n).map_id I)).trans ?_)
  rw [MonoidalClosed.pre_id]
  rfl

/-- Restrictions of algebras compose. -/
theorem rowAlgRestrict_comp {K : Fin n → SimplexCategory} (f : I ⟶ J) (g : J ⟶ K) :
    rowAlgRestrict k hπ hdeg hn hgood l (f ≫ g) =
      rowAlgRestrict k hπ hdeg hn hgood l g ≫ rowAlgRestrict k hπ hdeg hn hgood l f := by
  refine (cancel_mono (rowAlg π n k I l).ι).1 ((rowAlgRestrict_ι k hπ hdeg hn hgood l _).trans ?_)
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    (rowAlgRestrict_ι k hπ hdeg hn hgood l f))).symm
  refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    (rowAlgRestrict_ι k hπ hdeg hn hgood l g))).symm
  refine Eq.trans (congrArg (Subcomplex.ι _ ≫ ·) ?_) (Category.assoc _ _ _).symm
  exact (congrArg (fun F : NDelta.over.{u} I ⟶ NDelta.over.{u} K => (MonoidalClosed.pre F).app _)
    ((NDelta.overFunctor.{u} n).map_comp f g)).trans
      (NatTrans.congr_app (MonoidalClosed.pre_map _ _) _)

/-- Restriction to two disjoint ends is an inner fibration. -/
theorem innerFibration_lift_rowAlgRestrict {f g : I ⟶ J} (hf : ∀ i, Mono (f i))
    (hg : ∀ i, Mono (g i)) {i : Fin n} (hfg : ∀ x y, f i x ≠ g i y) :
    InnerFibration (lift (rowAlgRestrict k hπ hdeg hn hgood l f)
      (rowAlgRestrict k hπ hdeg hn hgood l g)) := by
  have := Checks.MoritaMapping.mono_overMap.{u} f hf
  have := Checks.MoritaMapping.mono_overMap.{u} g hg
  have := innerFibration_deltaPower_proj (hπ (op l)) (n := n) k
  exact innerFibration_lift_of_restrict (q := deltaPower.proj (π.app (op l)) n k)
    (v := NDelta.overProj.{u} J) (Checks.MoritaMapping.overMap_app_ne.{u} hfg) rfl rfl
    (rowAlg_eq_inf_fullSubcomplex k J l) (rowAlg_eq_inf_fullSubcomplex k I l)
    (rowAlg_eq_inf_fullSubcomplex k I l) (rowAlgRestrict_ι k hπ hdeg hn hgood l f)
    (rowAlgRestrict_ι k hπ hdeg hn hgood l g)

end Supplements
