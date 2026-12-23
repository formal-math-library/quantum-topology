import Canon.Lemmas.InfinityCat.MarkedDescent.VanishingValues
import Canon.Lemmas.SatakeTheory.Existence.LinkedFamilies
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.Proofs.GluedUnit

/-!
# Compact unit sheaves on linked families: one pair of labels

Let the locus of affine parameters where two labels are linked be cut out by finitely many affine
parts outside it.  A sheaf on the linked families that is zero over these parts is determined by
its restriction to the families for which the two labels are linked everywhere.  So the unit sheaf
on the linked families is compact when it is so over the affine parts and for the additional link.

## Main definitions and results

* `SatakeTheory.IsCutOut`: sets of vertices cut out by affine parts.
* `SatakeTheory.HasCompactUnit.of_isCutOut`: compact units glue along sets that are cut out.
* `SatakeTheory.HasCompactUnit.linkedFamilies_of_isCutOut`: the statement.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open InfinityCat.MarkedPair InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.FamilySheaves
open DerivedGeometry
open scoped Cardinal

noncomputable section

namespace SatakeTheory

variable {M S U B : SSet.{u + 1}} (p : M ⟶ S ⊗ NFin.{u + 1})

/-- A set of vertices of affine parameters is *cut out* if finitely many affine parts that miss it
detect zero objects over every vertex outside it. -/
def IsCutOut (v : U ⟶ S) (Λ : Set (U _⦋0⦌)) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (V : ι → SSet.{u + 1}) (r : ∀ a, V a ⟶ U),
    (∀ a, Mono (r a) ∧ leftFibrations (r a) ∧ (∃ x : (V a) _⦋0⦌, IsStronglyInitial x) ∧
      ∀ x, (r a).app _ x ∉ Λ) ∧
    ∀ y ∉ Λ, ∀ m ∈ vanishingValues (oneProj p) v {y' | ∃ a x, (r a).app _ x = y'} y,
      (oneProj p).app _ m = v.app _ y → IsFibreZero (oneProj p) m

variable {p} [Quasicategory S] {hp : IsModuleFamily p} {b : B ⟶ S} {J : Type}
  {Λ : J → J → Set (U _⦋0⦌)}

omit [Quasicategory S] in
/-- More links leave fewer families. -/
theorem linkedFamilies_anti (v : U ⟶ S) {Λ' : J → J → Set (U _⦋0⦌)} (h : ∀ i j, Λ i j ⊆ Λ' i j) :
    linkedFamilies b v Λ' ≤ linkedFamilies b v Λ := fun _ _ hx i j m θ hθ =>
  hx i j m θ fun e => h i j (hθ e)

omit [Quasicategory S] in
/-- A set closed under sources of edges contains all vertices of a simplex if the last one. -/
theorem mem_of_lastVertex_mem {P : Set (U _⦋0⦌)}
    (hP : ∀ {x y : U _⦋0⦌}, SSet.Edge x y → y ∈ P → x ∈ P) {m : ℕ} (κ : U _⦋m⦌)
    (h : U.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op κ ∈ P) (e : ⦋0⦌ ⟶ ⦋m⦌) :
    U.map e.op κ ∈ P := by
  refine hP (SSet.Edge.mk (U.map (SimplexCategory.mkOfLe (e.toOrderHom 0) (Fin.last m)
    (Fin.le_last _)).op κ) ?_ ?_) h
  · refine (Functor.map_comp_apply U _ _ κ).symm.trans (congrArg (fun r => U.map r κ) ?_)
    exact congrArg Quiver.Hom.op (by ext i; fin_cases i; rfl)
  · refine (Functor.map_comp_apply U _ _ κ).symm.trans (congrArg (fun r => U.map r κ) ?_)
    exact congrArg Quiver.Hom.op (by ext i; fin_cases i; rfl)

/-- **The unit sheaf on a left fibration** over affine parameters is compact if it is so over the
parts that cut out finitely many sets and on a simplicial subset that contains everything over these
sets. -/
theorem HasCompactUnit.of_isCutOut
    (hS : HasColimitsOfShape (Limits.pushout intervalZero.{u + 1} intervalZero.{u + 1}) S)
    {v : U ⟶ S} (hv : leftFibrations v) {c : U _⦋0⦌} (hc : IsStronglyInitial c)
    {L : SSet.{u + 1}} {f : L ⟶ U} (hf : leftFibrations f) {E : Type} [Finite E]
    {Λ : E → Set (U _⦋0⦌)} (hcut : ∀ e, IsCutOut p v (Λ e))
    (h₁ : ∀ (e : E) {V : SSet.{u + 1}} (r : V ⟶ U), leftFibrations r →
      (∃ x : V _⦋0⦌, IsStronglyInitial x) → (∀ x, r.app _ x ∉ Λ e) →
        ∃ (L' : SSet.{u + 1}) (a : L' ⟶ L) (f' : L' ⟶ V), IsPullback a f' f r ∧
          HasCompactUnit hp (f' ≫ r ≫ v))
    {Z : SSet.{u + 1}} (i : Z ⟶ L) [Mono i] (h₂ : HasCompactUnit hp (i ≫ f ≫ v))
    (hi : ∀ (m : ℕ) (κ : L _⦋m⦌), (∀ e, f.app _ (L.map (SimplexCategory.const ⦋0⦌ ⦋m⦌
      (Fin.last m)).op κ) ∈ Λ e) → κ ∈ (Subcomplex.range i).obj (op ⦋m⦌)) :
    HasCompactUnit hp (f ≫ v) := by
  choose ι _ V r hr hdet using hcut
  choose L' a f' hsq hL' using fun x : Σ e, ι e =>
    h₁ x.1 (r x.1 x.2) (hr x.1 x.2).2.1 (hr x.1 x.2).2.2.1 (hr x.1 x.2).2.2.2
  have : ∀ x, Mono (a x) := fun x =>
    MorphismProperty.of_isPullback (P := .monomorphisms _) (hsq x).flip (hr x.1 x.2).1
  have := hv.innerFibration
  have : Quasicategory U := quasicategory_of_innerFibration v
  have := hf.innerFibration
  have : Quasicategory L := quasicategory_of_innerFibration f
  refine HasCompactUnit.of_kernel (SSet.leftHornInclusions.{u + 1}.rlp.comp_mem _ _ hf hv)
    (fun x => MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) (hsq x).flip
      (hr x.1 x.2).2.1)
    (fun x => ?_) (fun x => ?_) i h₂ fun N hN m κ hκ => ?_
  · obtain ⟨y, hy⟩ := (hr x.1 x.2).2.2.1
    exact (isAffineMorphism_of_hasPushouts hS hv
      (SSet.leftHornInclusions.{u + 1}.rlp.comp_mem _ _ (hr x.1 x.2).2.1 hv) hc hy).of_isPullback
        (hsq x).flip hf
  · rw [square_comp (hsq x).w v]
    exact hL' x
  · let κ₀ := L.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op κ
    obtain ⟨e, hy⟩ : ∃ e, f.app _ κ₀ ∉ Λ e := not_forall.1 fun h => hκ (hi m κ h)
    have hq := hp.isCoCartesianFibration_one
    have hval : ∀ {n : SimplexCategoryᵒᵖ} (z : L.obj n)
        (N' : (sectionsOver (oneProj p) (f ≫ v)).obj n),
        (oneProj p).app n ((sectionsFamily p (f ≫ v)).app n (z, N')) =
          v.app n (f.app n z) := fun {n} z N' => by
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app (sectionFamily_comp (q := oneProj p)
        (g := fst _ Δ[0] ≫ f ≫ v) (t := stdSimplex.obj₀Equiv.symm 0)) n)
          ((z, N') : (_ ⊗ sectionsOver (oneProj p) (f ≫ v)).obj n)
      rw [baseAt_fst] at h
      exact h
    refine hdet e _ hy _ ?_ (hval κ₀ N)
    rintro y' ⟨x, y, rfl⟩ g w hw hqw h₁
    obtain ⟨g', hg₁, hg⟩ := hf.exists_lift_edge κ₀ g.edge g.src_eq
    obtain ⟨x', hx', -⟩ := exists_app_of_isPullback (hsq ⟨e, x⟩) (L.δ 0 g') y
      (by rw [δ_naturality_apply, hg, g.tgt_eq])
    obtain ⟨F, hF⟩ := hq.exists_isAssociatedFunctor (g.map v)
    let Γ := sectionsFamily p (f ≫ v)
    let T := (sectionsOver (oneProj p) (f ≫ v) : SSet.{u + 1})
    have hδ : ∀ i : Fin 2, SimplicialObject.δ (InfinityCat.fibre (p ≫ snd S NFin.{u + 1})
        (NFin.pt.{u + 1} 1) : SSet.{u + 1}) i (Γ.app (op ⦋1⦌) (g', T.σ 0 N)) =
          Γ.app (op ⦋0⦌) (L.δ i g', N) := fun i => by
      refine (δ_naturality_apply Γ i _).symm.trans (congrArg (Γ.app (op ⦋0⦌)) (Prod.ext rfl ?_))
      fin_cases i
      · exact δ_comp_σ_self_apply (i := (0 : Fin 1)) N
      · exact δ_comp_σ_succ_apply (i := (0 : Fin 1)) N
    let z : (InfinityCat.fibre (oneProj p) (v.app _ (f.app _ κ₀)) : SSet.{u + 1}) _⦋0⦌ :=
      ⟨Γ.app _ (κ₀, N), (vertex_mem_fibre_iff _ _ _).2 (hval κ₀ N)⟩
    have h := hN ⟨e, x⟩ x'
    rw [hx'] at h
    refine (hF.isFibreZero_iff hq z hw hqw h₁).2 ((hF.isFibreZero_iff hq z
      (isCoCartesianEdge_sectionFamily (q := oneProj p) g' N) ((hval g' _).trans (congrArg _ hg))
        ((hδ 1).trans (congrArg (fun k => Γ.app (op ⦋0⦌) (k, N)) hg₁))).1 ?_)
    exact (congrArg (IsFibreZero (oneProj p)) (hδ 0)).mpr h

/-- **The unit sheaf on linked families** is compact if it is so where two labels are not linked and
when these labels are linked everywhere. -/
theorem HasCompactUnit.linkedFamilies_of_isCutOut
    (hS : HasColimitsOfShape (Limits.pushout intervalZero.{u + 1} intervalZero.{u + 1}) S)
    {v : U ⟶ S} (hv : leftFibrations v) {c : U _⦋0⦌} (hc : IsStronglyInitial c)
    (hb : leftFibrations b)
    (hΛ : ∀ (i j : J) {x y : U _⦋0⦌}, SSet.Edge x y → y ∈ Λ i j → x ∈ Λ i j) (i j : J)
    (hcut : IsCutOut p v (Λ i j))
    (h₁ : ∀ {V : SSet.{u + 1}} (r : V ⟶ U), leftFibrations r → (∃ x : V _⦋0⦌, IsStronglyInitial x) →
      (∀ x, r.app _ x ∉ Λ i j) →
        HasCompactUnit hp (linkedFamilies.proj b (r ≫ v) (fun i j => r.app _ ⁻¹' Λ i j) ≫ r ≫ v))
    (h₂ : HasCompactUnit hp (linkedFamilies.proj b v
      (fun i' j' => {y | i' = i ∧ j' = j ∨ y ∈ Λ i' j'}) ≫ v)) :
    HasCompactUnit hp (linkedFamilies.proj b v Λ ≫ v) :=
  .of_isCutOut hS hv hc (leftFibrations_linkedFamilies b v Λ hb hΛ) (fun _ : Unit => hcut)
    (fun _ _ r hr hx hrx => ⟨_, _, _, isPullback_linkedFamilies b v Λ r, h₁ r hr hx hrx⟩)
    (Subcomplex.homOfLE (linkedFamilies_anti v fun _ _ _ => Or.inr)) h₂
    fun _ κ hκ => ⟨⟨κ.1, fun i' j' m' θ hθ => by
      by_cases h : i' = i ∧ j' = j
      · obtain ⟨rfl, rfl⟩ := h
        refine κ.2 i' j' m' θ fun e => ?_
        rw [← Functor.map_comp_apply]
        exact mem_of_lastVertex_mem (hΛ i' j') κ.1.1.1 (hκ ()) (e ≫ θ.unop)
      · exact κ.2 i' j' m' θ fun e => (hθ e).resolve_left h⟩, rfl⟩

end SatakeTheory
