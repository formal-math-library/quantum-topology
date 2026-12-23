import Canon.Lemmas.LanglandsSpectral.HK.Proofs.FiniteSlice
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.AffineStages
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.IndAffine

/-!
# Prestacks classified by ind-affine functors

Let a prestack in groupoids be classified on reduced algebras by an ind-affine functor of sets.
Then it is an increasing union of closed affine parts.

## Main results

* `SatakeTheory.CoarseFunctor.nonempty_affineStages_of_classified`
-/

universe u

open CategoryTheory Opposite DerivedGeometry LanglandsSpectral AlgebraicGeometry
open LanglandsTheory.Kashiwara (CutOut)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] {Z : ClassicalPrestack k} {F : CommAlgCat.{u} k ⥤ Type u}
  {c : ∀ z : Z.obj, F.obj (Z.p.obj z)}

section

variable (hc : ∀ {z z' : Z.obj} (φ : z ⟶ z'), F.map (Z.p.map φ) (c z) = c z')

include hc

/-- The part of a prestack on which a class lies in a closed part is cut out. -/
theorem cutOut_of_equations {S : ∀ A : CommAlgCat.{u} k, Set (F.obj A)}
    (hS : ∀ (A : CommAlgCat.{u} k) (a : F.obj A), ∃ t : Finset A, ∀ (A' : CommAlgCat.{u} k)
      (g : A ⟶ A'), F.map g a ∈ S A' ↔ ∀ x ∈ t, g.hom x = 0) :
    CutOut Z {z | c z ∈ S _}
      {z | ∀ (z' : Z.obj) (_ : z ⟶ z'), IsReduced (Z.p.obj z') → c z' ∈ S _ →
        Subsingleton (Z.p.obj z')} := by
  intro a ha
  obtain ⟨t, ht⟩ := hS _ (c a)
  have hmem : ∀ {b : Z.obj} (φ : a ⟶ b), c b ∈ S _ ↔ ∀ x ∈ t, (Z.p.map φ).hom x = 0 :=
    fun φ => by rw [← hc φ]; exact ht _ _
  refine ⟨t, fun b φ hb => ⟨hmem φ, fun h => ?_, fun h b' ψ hb' hS' => ?_⟩⟩
  · by_contra hI
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hI
    let q : Z.p.obj b ⟶ .of k (Z.p.obj b ⧸ m) := CommAlgCat.ofHom (Ideal.Quotient.mkₐ k m)
    obtain ⟨b', ψ, hψ⟩ := Z.exists_lift b q
    have e : Z.p.obj b' = .of k (Z.p.obj b ⧸ m) := @IsHomLift.codomain_eq _ _ _ _ Z.p _ _ _ _ q _ hψ
    have hq : Z.p.map ψ = q ≫ eqToHom e.symm :=
      (@IsHomLift.fac' _ _ _ _ Z.p _ _ _ _ q _ hψ).trans (Category.id_comp _)
    have hred : IsReduced (CommAlgCat.of k (Z.p.obj b ⧸ m)) :=
      letI := Ideal.Quotient.field m
      inferInstanceAs (IsReduced (Z.p.obj b ⧸ m))
    have hS' : c b' ∈ S _ := (hmem (φ ≫ ψ)).2 fun x hx => by
      rw [Z.p.map_comp, hq]
      have h0 : q.hom ((Z.p.map φ).hom x) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.2 (hle (Ideal.subset_span ⟨x, hx, rfl⟩))
      exact (congrArg (eqToHom e.symm).hom h0).trans (map_zero _)
    have := h b' ψ (e ▸ hred) hS'
    rw [e] at this
    exact hm.ne_top (Ideal.Quotient.subsingleton_iff.1 this)
  · have hle : Ideal.span ((Z.p.map φ).hom '' (t : Set (Z.p.obj a))) ≤
        RingHom.ker (Z.p.map ψ).hom := Ideal.span_le.2 <| by
      rintro _ ⟨x, hx, rfl⟩
      have := (hmem (φ ≫ ψ)).1 hS' x hx
      rwa [Z.p.map_comp] at this
    have h1 : (Z.p.map ψ).hom 1 = 0 := hle (h ▸ Submodule.mem_top)
    exact subsingleton_of_zero_eq_one (h1.symm.trans (map_one _))

end

variable (hc : ∀ {z z' : Z.obj} (φ : z ⟶ z'), F.map (Z.p.map φ) (c z) = c z')
  (hiso : ∀ {z z' : Z.obj} (e : Z.p.obj z = Z.p.obj z'), IsReduced (Z.p.obj z) →
    F.map (eqToHom e) (c z) = c z' → ∃! φ : z ⟶ z', Z.p.map φ = eqToHom e)

include hiso in
/-- Morphisms to a point over a reduced algebra are determined by their maps of algebras. -/
theorem hom_ext_of_classified {x y : Z.obj} (hy : IsReduced (Z.p.obj y)) {ψ ψ' : x ⟶ y}
    (h : Z.p.map ψ = Z.p.map ψ') : ψ = ψ' := by
  obtain ⟨χ, ⟨h₁, h₂⟩, -⟩ := Z.existsUnique_factor ψ ψ' (𝟙 _) ((Category.comp_id _).trans h)
  have := (hiso (z := y) rfl hy (Functor.map_id_apply F _ _)).unique h₁ (Z.p.map_id y)
  rw [← h₂, this, Category.comp_id]

include hc hiso in
/-- **A prestack classified by an ind-affine functor is an increasing union of affine parts.** -/
theorem nonempty_affineStages_of_classified (hF : IsIndAffine F)
    (hsurj : ∀ A : CommAlgCat.{u} k, _root_.IsReduced A → ∀ a : F.obj A,
      ∃ (z : Z.obj) (e : Z.p.obj z = A), F.map (eqToHom e) (c z) = a) :
    Nonempty (AffineStages Z) := by
  obtain ⟨S, hmono, hex, heq, haff⟩ := hF
  have hmap : ∀ n {A A' : CommAlgCat.{u} k} (g : A ⟶ A') {a : F.obj A}, a ∈ S n A →
      F.map g a ∈ S n A' := fun n A A' g a ha => by
    obtain ⟨t, ht⟩ := heq n A a
    refine (ht A' g).2 fun x hx => ?_
    have := (ht A (𝟙 A)).1 (by rwa [Functor.map_id_apply]) x hx
    exact (congrArg g.hom this).trans (map_zero _)
  have hz : ∀ n, ∃ z : Z.obj, Algebra.FiniteType k (Z.p.obj z) ∧
      ∀ a : Z.obj, _root_.IsReduced (Z.p.obj a) →
        (c a ∈ S n _ ↔ Nonempty (z ⟶ a)) ∧ Subsingleton (z ⟶ a) := by
    intro n
    obtain ⟨B, u, hB, hu, huniv⟩ := haff n
    obtain ⟨z, p, hfin, hp, hfac⟩ : ∃ (z : Z.obj) (p : B ⟶ Z.p.obj z),
        Algebra.FiniteType k (Z.p.obj z) ∧ F.map p u = c z ∧
        ∀ {A : CommAlgCat.{u} k} (g : B ⟶ A), _root_.IsReduced A →
          ∃! g' : Z.p.obj z ⟶ A, p ≫ g' = g := by
      let q : B ⟶ .of k (B ⧸ nilradical B) := CommAlgCat.ofHom (Ideal.Quotient.mkₐ k _)
      obtain ⟨z, e, he⟩ := hsurj (.of k (B ⧸ nilradical B))
        ReducedPoints.isReduced_quotient_nilradical (F.map q u)
      refine ⟨z, q ≫ eqToHom e.symm, e ▸ (inferInstance : Algebra.FiniteType k (B ⧸ nilradical B)),
        ?_, fun {A} g hA => ?_⟩
      · rw [Functor.map_comp_apply, ← he, ← Functor.map_comp_apply, eqToHom_trans, eqToHom_refl,
          Functor.map_id_apply]
      · have hg : ∀ x ∈ nilradical B, g.hom x = 0 := fun x hx =>
          ((mem_nilradical.1 hx).map g.hom).eq_zero
        let g₀ : CommAlgCat.of k (B ⧸ nilradical B) ⟶ A :=
          CommAlgCat.ofHom (Ideal.Quotient.liftₐ _ g.hom hg)
        have hg₀ : q ≫ g₀ = g := rfl
        refine ⟨eqToHom e ≫ g₀, by simp [hg₀], fun g' hg' => ?_⟩
        have : Epi q := ConcreteCategory.epi_of_surjective _ Ideal.Quotient.mk_surjective
        have h : q ≫ eqToHom e.symm ≫ g' = q ≫ g₀ := (Category.assoc _ _ _).symm.trans hg'
        rw [← (cancel_epi q).1 h, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    have hm : ∀ {a : Z.obj} (m : z ⟶ a), F.map (p ≫ Z.p.map m) u = c a := fun m => by
      rw [Functor.map_comp_apply, hp, hc]
    refine ⟨z, hfin, fun a ha => ⟨⟨fun h => ?_, fun ⟨m⟩ => hm m ▸ hmap n _ hu⟩, ⟨fun m m' => ?_⟩⟩⟩
    · obtain ⟨g, hg, -⟩ := huniv _ _ h
      obtain ⟨g', rfl, -⟩ := hfac g ha
      obtain ⟨a', l, hl⟩ := Z.exists_lift z g'
      have e : Z.p.obj a' = Z.p.obj a := @IsHomLift.codomain_eq _ _ _ _ Z.p _ _ _ _ g' _ hl
      have hl' : Z.p.map l = g' ≫ eqToHom e.symm :=
        (@IsHomLift.fac' _ _ _ _ Z.p _ _ _ _ g' _ hl).trans (Category.id_comp _)
      obtain ⟨φ, -, -⟩ := hiso e (e ▸ ha) (by
        rw [← hm l, hl', ← Functor.map_comp_apply, ← hg]
        simp)
      exact ⟨l ≫ φ⟩
    · exact hom_ext_of_classified hiso ha ((hfac (p ≫ Z.p.map m) ha).unique rfl
        ((huniv _ _ (hmap n (p ≫ Z.p.map m) hu)).unique ((hm m').trans (hm m).symm) rfl))
  choose z hzf hz using hz
  exact ⟨{
    part n := {a | c a ∈ S n _}
    off n := {a | ∀ (a' : Z.obj) (_ : a ⟶ a'),
      _root_.IsReduced (Z.p.obj a') → c a' ∈ S n _ → Subsingleton (Z.p.obj a')}
    point := z
    finiteType_point := hzf
    part_subset n a ha := hmono _ n.le_succ ha
    off_subset n a ha a' m hred h := ha a' m hred (hmono _ n.le_succ h)
    cutOut n := cutOut_of_equations hc (heq n)
    exists_mem_part a _ := hex _ _
    mem_part_iff n a ha := (hz n a ha).1
    subsingleton_hom n a ha := (hz n a ha).2 }⟩

end SatakeTheory.CoarseFunctor
