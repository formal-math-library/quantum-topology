import Canon.Lemmas.DerivedGeometry.IndProper.BaseChange
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.Strata

/-!
# Morphisms between sheaves with the same parts

Let `F i` be functors from sheaves on `P` to sheaves on `U`, both over `W_dR`, that respect a
finite lattice of cut-out loci of `W`.  Morphisms from a sheaf `V`, resolved on strata by morphisms
`F i (E i) ⟶ V`, to a sheaf `G` for which the `E i` represent morphisms out of the values of the
`F i` are those on a locus that lies in all others and detects the endomorphisms of the `E i`.

## Main results

* `SatakeTheory.Tori.isEquivalence_restrictTo_univ`: restriction to the locus of all points;
* `SatakeTheory.Tori.exists_hom_of_parts`: morphisms between sheaves with the same parts.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Simplicial Opposite
  MonoidalCategory CartesianMonoidalCategory SSet DerivedGeometry InfinityCat InfinityFoundations

noncomputable section

namespace SatakeTheory.Tori

open DerivedGeometry.Prestack DerivedGeometry.ClassicalPrestack LanglandsTheory.Kashiwara

variable {k : Type u} [Field k] [CharZero k] {W : ClassicalPrestack k} {U P : Prestack k}
  {t : U ⟶ deRham W} {t' : P ⟶ deRham W} {S O : Set W.obj}

omit [CharZero k] in
/-- The part of all points is the prestack. -/
theorem isIso_subprestackMap {Y : Prestack k} {A : Set (Y.points _⦋0⦌)}
    (hA : ∀ a b, SSet.Edge a b → a ∈ A → b ∈ A) (h : A = Set.univ) :
    IsIso (subprestackMap Y hA) := by
  subst h
  have hr : Subcomplex.range (𝟙 Y.points) ≤ InfinityCat.fullSubcomplex Y.points Set.univ :=
    fun _ _ _ _ => trivial
  let s : Y ⟶ subprestack Y hA := ObjectProperty.homMk (Over.homMk (Subcomplex.lift _ hr)
    ((Subcomplex.lift_ι_assoc _ hr _).trans (Category.id_comp _)))
  have hs : s ≫ subprestackMap Y hA = 𝟙 Y :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Subcomplex.lift_ι _ hr))
  have hs' : subprestackMap Y hA ≫ s = 𝟙 _ := ObjectProperty.hom_ext _ (Over.OverMorphism.ext
    ((cancel_mono (InfinityCat.fullSubcomplex Y.points _).ι).1 ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (Subcomplex.lift_ι _ hr)).trans
        ((Category.comp_id _).trans (Category.id_comp _).symm)))))
  exact ⟨s, hs', hs⟩

/-- Restriction to the locus of all points is an equivalence. -/
theorem isEquivalence_restrictTo_univ (h : CutOut W S O) (hS : S = Set.univ) :
    (restrictTo t h).IsEquivalence := by
  subst hS
  have := isIso_subprestackMap (subprestack.preimage_closed h.deRhamSet_closed t)
    (Set.eq_univ_of_forall fun _ => trivial)
  exact isEquivalence_sheafPullback_of_isIso _

/-- Morphisms on a locus out of a sheaf without homology over the complementary one. -/
theorem AcyclicOver.subsingleton_restrictTo_iff (h : CutOut W S O) {N G : qcohHo.obj (op U)}
    (hN : AcyclicOver t O N) :
    Subsingleton ((restrictTo t h).obj N ⟶ (restrictTo t h).obj G) ↔ Subsingleton (N ⟶ G) :=
  (Equiv.ofBijective _ (hN.bijective_map h G)).symm.subsingleton_congr

/-- No homology over a locus implies none over smaller ones. -/
theorem AcyclicOver.mono {S S' : Set W.obj} {N : qcohHo.obj (op U)} (hN : AcyclicOver t S N)
    (h : S' ⊆ S) : AcyclicOver t S' N := fun y hy => hN y (h hy)

variable {ι : Type u} (F : ι → qcohHo.obj (op P) ⥤ qcohHo.obj (op U))
  (hFO : ∀ {S O : Set W.obj} (_ : CutOut W S O) i N, AcyclicOver t' O N →
    AcyclicOver t O ((F i).obj N))
  (hFS : ∀ {S O : Set W.obj} (h : CutOut W S O) i {N N' : qcohHo.obj (op P)} (f : N ⟶ N'),
    IsIso ((restrictTo t' h).map f) → IsIso ((restrictTo t h).map ((F i).map f)))
  {G : qcohHo.obj (op U)} {E : ι → qcohHo.obj (op P)} (b : ∀ i, (F i).obj (E i) ⟶ G)
  (hb : ∀ i N, Function.Bijective fun f : N ⟶ E i => (F i).map f ≫ b i) {S₀ O₀ : Set W.obj}
  (h₀ : CutOut W S₀ O₀)

include hFO hb in
/-- Morphisms into `E i` that agree on a locus after composition with `b i` agree there. -/
theorem restrictTo_map_eq_of_comp {i : ι} {N : qcohHo.obj (op P)} {g g' : N ⟶ E i}
    (h : (restrictTo t h₀).map ((F i).map g ≫ b i) = (restrictTo t h₀).map ((F i).map g' ≫ b i)) :
    (restrictTo t' h₀).map g = (restrictTo t' h₀).map g' := by
  obtain ⟨N', μ, hN', hμ, -⟩ := exists_part t' h₀ N
  have h₂ : μ ≫ g = μ ≫ g' := (hb i N').1 ((((hFO h₀ i N' hN').bijective_map h₀ G).1 (by
    simp only [Functor.map_comp, Category.assoc] at h ⊢
    rw [h])))
  rw [← cancel_epi ((restrictTo t' h₀).map μ), ← Functor.map_comp, h₂, Functor.map_comp]

include hFO hFS hb in
/-- A morphism `V ⟶ G` on a locus has the given composite with a morphism out of a value of `F i`
as soon as it has on a smaller locus that detects endomorphisms. -/
theorem map_comp_eq_of_smaller (h : CutOut W S O) (hS₀ : S₀ ⊆ S) {i : ι} {V : qcohHo.obj (op U)}
    (a : (F i).obj (E i) ⟶ V)
    (hend : ∀ {N : qcohHo.obj (op P)} (ν g : N ⟶ E i), AcyclicOver t' O N →
      IsIso ((restrictTo t' h).map ν) → (restrictTo t' h₀).map g = (restrictTo t' h₀).map ν → g = ν)
    (φ : (restrictTo t h).obj V ⟶ (restrictTo t h).obj G)
    (hφ : ∀ Q, restrictTo t h₀ = restrictTo t h ⋙ Q →
      Q.map ((restrictTo t h).map a ≫ φ) = Q.map ((restrictTo t h).map (b i))) :
    (restrictTo t h).map a ≫ φ = (restrictTo t h).map (b i) := by
  obtain ⟨N, ν, hN, hν, -⟩ := exists_part t' h (E i)
  have hiso := hFS h i ν hν
  obtain ⟨u, hu⟩ := ((hFO h i N hN).bijective_map h G).2
    ((restrictTo t h).map ((F i).map ν) ≫ (restrictTo t h).map a ≫ φ)
  obtain ⟨g, rfl⟩ := (hb i N).2 u
  obtain ⟨Q, hQ⟩ := exists_restrictTo_comp t h h₀ hS₀
  -- the two morphisms agree on the smaller locus
  have h₁ : (restrictTo t h₀).map ((F i).map g ≫ b i) =
      (restrictTo t h₀).map ((F i).map ν ≫ b i) := by
    have : (restrictTo t h ⋙ Q).map ((F i).map g ≫ b i) =
        (restrictTo t h ⋙ Q).map ((F i).map ν ≫ b i) := by
      refine (congrArg Q.map hu).trans ?_
      rw [Functor.map_comp, hφ Q hQ, ← Functor.map_comp, ← Functor.map_comp]
      rfl
    rw [hQ]
    exact this
  obtain rfl : g = ν := hend ν g hN hν (restrictTo_map_eq_of_comp F hFO b hb h₀ h₁)
  rw [← cancel_epi ((restrictTo t h).map ((F i).map g)), ← hu]
  simp only [Functor.map_comp]

variable [iH : ∀ T : Prestack k, HasShift (qcohHo.obj (op T)) ℤ]

include hFO hFS hb in
/-- Morphisms of negative degree out of the values on a locus. -/
theorem subsingleton_restrictTo_values [∀ i, (F i).CommShift ℤ] (h : CutOut W S O) (i : ι) (m : ℤ)
    (hdeg : Subsingleton ((restrictTo t' h).obj (E i) ⟶ (restrictTo t' h).obj ((E i)⟦m⟧))) :
    Subsingleton ((restrictTo t h).obj ((F i).obj (E i)) ⟶ (restrictTo t h).obj (G⟦m⟧)) := by
  obtain ⟨N, ν, hN, hν, -⟩ := exists_part t' h (E i)
  have hiso := hFS h i ν hν
  refine subsingleton_hom_of_isIso (inv ((restrictTo t h).map ((F i).map ν))) inferInstance
    (((hFO h i N hN).subsingleton_restrictTo_iff h).2 ?_)
  exact subsingleton_map_shift (F i) (b i) (fun N => (hb i N).2)
    ((hN.subsingleton_restrictTo_iff h).1 (subsingleton_hom_of_isIso _ hν hdeg))

variable [iP : ∀ T : Prestack k, Preadditive (qcohHo.obj (op T))]
  [iZ : ∀ T : Prestack k, HasZeroObject (qcohHo.obj (op T))]
  [iA : ∀ (T : Prestack k) (n : ℤ), (shiftFunctor (qcohHo.obj (op T)) n).Additive]
  [iT : ∀ T : Prestack k, Pretriangulated (qcohHo.obj (op T))]
  (hψ : ∀ T : Prestack k,
    letI : HasShift (hoFunctor.obj (QCoh T : SSet.{u + 1})) ℤ := iH T
    ∃ ψ : SuspensionIso (QCoh T : SSet.{u + 1})
      (shiftFunctor (hoFunctor.obj (QCoh T : SSet.{u + 1})) (1 : ℤ)),
      ∀ K : Triangle (qcohHo.obj (op T)),
        K ∈ (distTriang (qcohHo.obj (op T))) ↔ IsCofiberTriangle ψ K)
  [∀ {S T : Prestack k} (φ : S ⟶ T), (sheafPullback φ).CommShift ℤ]
  [∀ {S T : Prestack k} (φ : S ⟶ T), (sheafPullback φ).IsTriangulated]
  [∀ T : Prestack k, HasCoproducts.{u} (qcohHo.obj (op T))]
  [∀ {S T : Prestack k} (φ : S ⟶ T) (J : Type u),
    PreservesColimitsOfShape (Discrete J) (sheafPullback φ)]

include hψ hFO hFS hb in
/-- **Morphisms between sheaves with the same parts** are those on a locus that lies in all others
and detects the endomorphisms of the parts. -/
theorem exists_hom_of_parts {R : Type*} {S O : R → Set W.obj} (h : ∀ r, CutOut W (S r) (O r))
    [SemilatticeSup R] [OrderBot R] [OrderTop R] [Finite R] [∀ i, (F i).CommShift ℤ]
    (hS : ∀ r s, S (r ⊔ s) = S r ∩ S s) (hbot : S ⊥ = Set.univ) (hS₀ : S₀ ⊆ S ⊤)
    {V : qcohHo.obj (op U)} (a : ∀ i, (F i).obj (E i) ⟶ V) (L : R → Set ι)
    (hL : ∀ r s, r ≤ s → L s ⊆ L r)
    (hcone : ∀ r (C : qcohHo.obj (op U)) (g : V ⟶ C)
      (d : C ⟶ (∐ fun i : L r => (F i).obj (E i))⟦(1 : ℤ)⟧),
      Triangle.mk (Sigma.desc fun i : L r => a i) g d ∈ distTriang (qcohHo.obj (op U)) →
        AcyclicOver t (exactPart S O r) C)
    (hdeg : ∀ r i (m : ℤ), m < 0 → Subsingleton
      ((restrictTo t' (h r)).obj (E i) ⟶ (restrictTo t' (h r)).obj ((E i)⟦m⟧)))
    (hend : ∀ r i {N : qcohHo.obj (op P)} (ν g g' : N ⟶ E i), AcyclicOver t' (O r) N →
      IsIso ((restrictTo t' (h r)).map ν) →
        (restrictTo t' h₀).map g = (restrictTo t' h₀).map g' → g = g')
    (φ₀ : (restrictTo t h₀).obj V ⟶ (restrictTo t h₀).obj G)
    (hφ₀ : ∀ i, (restrictTo t h₀).map (a i) ≫ φ₀ = (restrictTo t h₀).map (b i)) :
    (∀ m : ℤ, m < 0 → Subsingleton (V ⟶ G⟦m⟧)) ∧
      (∀ φ φ' : V ⟶ G, (restrictTo t h₀).map φ = (restrictTo t h₀).map φ' → φ = φ') ∧
        ∃ φ : V ⟶ G, (restrictTo t h₀).map φ = φ₀ ∧ ∀ i, a i ≫ φ = b i := by
  have hle : ∀ r, S ⊤ ⊆ S r := fun r => by
    rw [← sup_top_eq r, hS]
    exact Set.inter_subset_left
  -- on the smallest locus `V` is the sum of the terms in `L ⊤`
  obtain ⟨C, g, d, hT⟩ := Pretriangulated.distinguished_cocone_triangle
    (Sigma.desc fun i : L ⊤ => a i)
  have hC : AcyclicOver t (S ⊤) C := by
    have h0 : exactPart S O ⊤ = S ⊤ := Set.inter_eq_left.2 fun _ _ =>
      Set.mem_iInter₂.2 fun s hs => (hs le_top).elim
    exact h0 ▸ hcone ⊤ C g d hT
  have hiso : IsIso ((restrictTo t h₀).map (Sigma.desc fun i : L ⊤ => a i)) :=
    (Triangle.isZero₃_iff_isIso₁ _ ((restrictTo t h₀).map_distinguished _ hT)).1
      ((hC.mono hS₀).isZero_restrictTo h₀)
  have huniq : ∀ φ : (restrictTo t h₀).obj V ⟶ (restrictTo t h₀).obj G,
      (∀ i ∈ L ⊤, (restrictTo t h₀).map (a i) ≫ φ = (restrictTo t h₀).map (b i)) → φ = φ₀ := by
    intro φ hφ
    rw [← cancel_epi ((restrictTo t h₀).map (Sigma.desc fun i : L ⊤ => a i))]
    refine hom_ext_map_sigma _ fun i => ?_
    rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, Sigma.ι_desc, hφ i i.2, hφ₀]
  have htop : ∀ T, T = restrictTo t h₀ → ∀ φ : T.obj V ⟶ T.obj G,
      (∀ i ∈ L ⊤, T.map (a i) ≫ φ = T.map (b i)) → ∀ i, T.map (a i) ≫ φ = T.map (b i) := by
    rintro _ rfl φ hφ
    rw [huniq φ hφ]
    exact hφ₀
  obtain ⟨h₁, h₂, φ, hφ⟩ := exists_hom_of_strata hψ h hS a b L hL (fun r i m hm =>
    subsingleton_restrictTo_values F hFO hFS b hb (h r) i m (hdeg r i m hm)) hcone
      (fun r φ hφ i => map_comp_eq_of_smaller F hFO hFS b hb h₀ (h r) (hS₀.trans (hle r)) (a i)
        (fun ν g hN hν hg => hend r i ν g ν hN hν hg) φ fun Q hQ => by
          rw [Functor.map_comp]
          exact htop _ hQ.symm (Q.map φ) (fun j hj => (Q.map_comp _ _).symm.trans
            (congrArg Q.map (hφ j (hL r ⊤ le_top hj)))) i) ⊥
  have := isEquivalence_restrictTo_univ (t := t) (h ⊥) hbot
  have hext : ∀ φ φ' : V ⟶ G, (∀ i, a i ≫ φ = a i ≫ φ') → φ = φ' := fun φ φ' hφ => by
    refine sub_eq_zero.1 ?_
    rw [← cancel_mono ((shiftFunctorZero (qcohHo.obj (op U)) ℤ).inv.app G), zero_comp]
    refine (restrictTo t (h ⊥)).map_injective
      ((h₂ _ fun i _ => ?_).trans (Functor.map_zero _ _ _).symm)
    have h0 : a i ≫ (φ - φ') = 0 := by rw [Preadditive.comp_sub, hφ i, sub_self]
    rw [← Functor.map_comp, reassoc_of% h0, zero_comp, Functor.map_zero]
  refine ⟨fun m hm => @Function.Injective.subsingleton _ _ _ (restrictTo t (h ⊥)).map_injective
    (h₁ m hm), fun φ φ' hφ => hext φ φ' fun i => ?_, ?_⟩
  · obtain ⟨g, hg⟩ := (hb i _).2 (a i ≫ φ)
    obtain ⟨g', hg'⟩ := (hb i _).2 (a i ≫ φ')
    obtain ⟨N, ν, hN, hν, -⟩ := exists_part t' (h ⊥) (E i)
    have := isEquivalence_restrictTo_univ (t := t') (h ⊥) hbot
    have := isIso_of_reflects_iso ν (restrictTo t' (h ⊥))
    have hgg : ν ≫ g = ν ≫ g' := hend ⊥ i ν _ _ hN hν (by
      rw [Functor.map_comp, Functor.map_comp]
      exact congrArg _ (restrictTo_map_eq_of_comp F hFO b hb h₀ ((congrArg _ hg).trans
        ((Functor.map_comp _ _ _).trans ((congrArg _ hφ).trans
          ((Functor.map_comp _ _ _).symm.trans (congrArg _ hg'.symm)))))))
    rw [← hg, ← hg', (cancel_epi ν).1 hgg]
  · obtain ⟨φ, rfl⟩ := (restrictTo t (h ⊥)).map_surjective φ
    have hφ' : ∀ i, a i ≫ φ = b i := fun i =>
      (restrictTo t (h ⊥)).map_injective ((Functor.map_comp _ _ _).trans (hφ i))
    exact ⟨φ, huniq _ fun i _ => by rw [← Functor.map_comp, hφ'], hφ'⟩

end SatakeTheory.Tori

end
