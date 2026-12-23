import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.Devissage

/-!
# Morphisms out of a sheaf resolved on strata

Let `R` be a finite semilattice of cut-out loci `S r` in `W`, and let `a i : A i ⟶ V` be morphisms
of sheaves on a prestack over `W_dR` such that for every `r` the sum of the `A i` with `i` in a set
`L r` maps isomorphically to `V` over the points that lie in `S r` and in no smaller locus.  If the
`A i` have no morphisms of negative degree to a sheaf `G` on any locus, morphisms `A i ⟶ G` that
are compatible on each locus come from a morphism `V ⟶ G`.

## Main definitions

* `SatakeTheory.Tori.exactPart`: the points in `S r` and in no smaller locus.

## Main results

* `SatakeTheory.Tori.subsingleton_restrictTo_of_lt`: morphisms tested on smaller loci;
* `SatakeTheory.Tori.exists_hom_of_strata`: morphisms out of a resolved sheaf.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Simplicial Opposite
  MonoidalCategory CartesianMonoidalCategory SSet DerivedGeometry InfinityCat InfinityFoundations

noncomputable section

namespace SatakeTheory.Tori

open DerivedGeometry.Prestack DerivedGeometry.ClassicalPrestack LanglandsTheory.Kashiwara

variable {k : Type u} [Field k] [CharZero k] {W : ClassicalPrestack k} {U : Prestack k}
  (t : U ⟶ deRham W) {R : Type*} [SemilatticeSup R] {S O : R → Set W.obj}

/-- The points in the locus of `r` and in the complementary loci of all elements not below `r`. -/
def exactPart (S O : R → Set W.obj) (r : R) : Set W.obj := S r ∩ ⋂ s, ⋂ (_ : ¬ s ≤ r), O s

variable {t} [iH : ∀ T : Prestack k, HasShift (qcohHo.obj (op T)) ℤ]
  [iP : ∀ T : Prestack k, Preadditive (qcohHo.obj (op T))]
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

include hψ in
/-- **Morphisms on a locus tested on smaller loci.**  Let `M` have no homology over the points in
`S r` and in no smaller locus.  If on the smaller loci there are no morphisms of degree at most
zero from `M` to `G`, there are none on `S r`, and a morphism of degree one on `S r` vanishes as
soon as it does on the smaller loci. -/
theorem subsingleton_restrictTo_of_lt [Finite R] (h : ∀ r, CutOut W (S r) (O r))
    (hS : ∀ r s, S (r ⊔ s) = S r ∩ S s) (r : R) {M G : qcohHo.obj (op U)}
    (hM : AcyclicOver t (exactPart S O r) M)
    (hG : ∀ s, r < s → ∀ m : ℤ, m ≤ 0 →
      Subsingleton ((restrictTo t (h s)).obj M ⟶ (restrictTo t (h s)).obj (G⟦m⟧))) :
    (∀ m : ℤ, m ≤ 0 →
        Subsingleton ((restrictTo t (h r)).obj M ⟶ (restrictTo t (h r)).obj (G⟦m⟧))) ∧
      ∀ f : M ⟶ G⟦(1 : ℤ)⟧, (∀ s, r < s → (restrictTo t (h s)).map f = 0) →
        (restrictTo t (h r)).map f = 0 := by
  obtain ⟨M', e, hO, he, hpt⟩ := exists_part t (h r) M
  obtain ⟨n, c, hc, hc'⟩ : ∃ (n : ℕ) (c : ℕ → R), (∀ i < n, ¬ c i ≤ r) ∧
      ∀ s, ¬ s ≤ r → ∃ i < n, c i = s := by
    obtain ⟨l, hl⟩ := (Set.toFinite {s | ¬ s ≤ r}).exists_finset_coe
    have hl' : ∀ s, s ∈ l.toList ↔ ¬ s ≤ r := fun s => by
      rw [Finset.mem_toList, ← Finset.mem_coe, hl, Set.mem_ofPred_eq]
    refine ⟨l.toList.length, fun i => l.toList.getD i r, fun i hi => ?_, fun s hs => ?_⟩
    · show ¬ l.toList.getD i r ≤ r
      rw [List.getD_eq_getElem _ _ hi]
      exact (hl' _).1 (List.getElem_mem hi)
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ((hl' s).2 hs)
      exact ⟨i, hi, List.getD_eq_getElem _ _ hi⟩
  have hopen : AcyclicOver t (openPart (fun i => O (c i)) n) M' := fun y hy m => by
    refine (h r).homologyVanishes_of_subset t M'.as.as (fun a b g ha => ?_) (fun z hz hzS m => ?_)
      (fun z _ hzO => hO z hzO) hy m
    · exact Set.mem_iInter₂.2 fun i hi => (h (c i)).deRhamSet_open_closed _ _
        (g.map (Hom.points t)) (Set.mem_iInter₂.1 ha i hi)
    · refine (hpt z hzS m).2 (hM z ⟨hzS, Set.mem_iInter₂.2 fun s hs => ?_⟩ m)
      obtain ⟨i, hi, rfl⟩ := hc' s hs
      exact Set.mem_iInter₂.1 hz i hi
  have hiso : ∀ s, IsIso ((restrictTo t (h (s ⊔ r))).map e) := fun s => by
    obtain ⟨F, hF⟩ := exists_restrictTo_comp t (h r) (h (s ⊔ r))
      ((hS s r).trans_subset Set.inter_subset_right)
    rw [hF]
    exact @Functor.map_isIso _ _ _ _ _ _ F _ he
  obtain ⟨h₁, h₂⟩ := hopen.subsingleton_hom hψ n (fun i => S (c i)) (fun i => O (c i))
    (fun i _ => h (c i)) {T | ∃ s, ¬ s ≤ r ∧ T = S s} (fun T ⟨s, _, hs⟩ => ⟨O s, hs ▸ h s⟩)
    (fun i hi => ⟨c i, hc i hi, rfl⟩)
    (fun T ⟨s, hs, hT⟩ i hi => ⟨s ⊔ c i, fun hle => hs (le_sup_left.trans hle), by rw [hS, hT]⟩)
    (G := G) (fun T ⟨s, hs, hT⟩ O' hT' m hm => by
      subst hT
      exact hO.subsingleton_restrictTo hT' (h r) (h (s ⊔ r)) (hS s r)
        (subsingleton_hom_of_isIso _ (hiso s) (hG _ (right_lt_sup.2 hs) m hm)))
  refine ⟨fun m hm => ⟨fun a b => ?_⟩, fun f hf => ?_⟩
  · rw [← cancel_epi ((restrictTo t (h r)).map e)]
    obtain ⟨a', ha'⟩ := (hO.bijective_map (h r) _).2 ((restrictTo t (h r)).map e ≫ a)
    obtain ⟨b', hb'⟩ := (hO.bijective_map (h r) _).2 ((restrictTo t (h r)).map e ≫ b)
    exact ha'.symm.trans ((congrArg _ ((h₁ m hm).allEq a' b')).trans hb')
  · have h0 : e ≫ f = 0 := h₂ _ fun i hi => by
      rw [← (restrictTo t (h (c i))).map_zero]
      refine hO.restrictTo_map_injective (h (c i)) (h r) (h (c i ⊔ r)) (hS _ _) ?_
      simp only [Functor.map_comp, hf _ (right_lt_sup.2 (hc i hi)), comp_zero, Functor.map_zero]
    rw [← cancel_epi ((restrictTo t (h r)).map e), ← Functor.map_comp, h0, Functor.map_zero,
      comp_zero]

variable [∀ T : Prestack k, HasCoproducts.{u} (qcohHo.obj (op T))]
  [∀ {S T : Prestack k} (φ : S ⟶ T) (J : Type u),
    PreservesColimitsOfShape (Discrete J) (sheafPullback φ)]

include hψ in
/-- **Morphisms out of a sheaf resolved on strata.**  On every locus `V` has no morphisms of
negative degree to `G`, morphisms `V ⟶ G` are determined by their composites with the `a i`, and
there is one with composites the `b i`, when `hext` says that the `i` in `L r` decide on `S r`. -/
theorem exists_hom_of_strata [Finite R] (h : ∀ r, CutOut W (S r) (O r))
    (hS : ∀ r s, S (r ⊔ s) = S r ∩ S s) {ι : Type u} {A : ι → qcohHo.obj (op U)}
    {V G : qcohHo.obj (op U)} (a : ∀ i, A i ⟶ V) (b : ∀ i, A i ⟶ G) (L : R → Set ι)
    (hL : ∀ r s, r ≤ s → L s ⊆ L r)
    (hdeg : ∀ r i (m : ℤ), m < 0 →
      Subsingleton ((restrictTo t (h r)).obj (A i) ⟶ (restrictTo t (h r)).obj (G⟦m⟧)))
    (hcone : ∀ r (C : qcohHo.obj (op U)) (g : V ⟶ C) (d : C ⟶ (∐ fun i : L r => A i)⟦(1 : ℤ)⟧),
      Triangle.mk (Sigma.desc fun i : L r => a i) g d ∈ distTriang (qcohHo.obj (op U)) →
        AcyclicOver t (exactPart S O r) C)
    (hext : ∀ r (φ : (restrictTo t (h r)).obj V ⟶ (restrictTo t (h r)).obj G),
      (∀ i ∈ L r, (restrictTo t (h r)).map (a i) ≫ φ = (restrictTo t (h r)).map (b i)) →
        ∀ i, (restrictTo t (h r)).map (a i) ≫ φ = (restrictTo t (h r)).map (b i)) (r : R) :
    (∀ m : ℤ, m < 0 →
      Subsingleton ((restrictTo t (h r)).obj V ⟶ (restrictTo t (h r)).obj (G⟦m⟧))) ∧
    (∀ φ : (restrictTo t (h r)).obj V ⟶ (restrictTo t (h r)).obj (G⟦(0 : ℤ)⟧),
      (∀ i ∈ L r, (restrictTo t (h r)).map (a i) ≫ φ = 0) → φ = 0) ∧
    ∃ φ : (restrictTo t (h r)).obj V ⟶ (restrictTo t (h r)).obj G,
      ∀ i, (restrictTo t (h r)).map (a i) ≫ φ = (restrictTo t (h r)).map (b i) := by
  have := Finite.to_wellFoundedGT (α := R)
  induction r using WellFoundedGT.induction with | ind r ih => ?_
  obtain ⟨C, g, d, hT⟩ := Pretriangulated.distinguished_cocone_triangle
    (Sigma.desc fun i : L r => a i)
  have hC := hcone r C g d hT
  -- morphisms out of the sum of negative degree
  have hsum : ∀ s (m : ℤ), m < 0 → Subsingleton
      ((restrictTo t (h s)).obj (∐ fun i : L r => A i) ⟶ (restrictTo t (h s)).obj (G⟦m⟧)) :=
    fun s m hm => ⟨fun f f' => hom_ext_map_sigma _ fun i => (hdeg s i m hm).allEq _ _⟩
  have hι : ∀ s (i : L r), (restrictTo t (h s)).map (Sigma.ι (fun i : L r => A i) i) ≫
      (restrictTo t (h s)).map (Sigma.desc fun i : L r => a i) = (restrictTo t (h s)).map (a i) :=
    fun s i => by rw [← Functor.map_comp, Sigma.ι_desc]
  have hag : ∀ i : L r, a i ≫ g = 0 := fun i => by
    rw [← Sigma.ι_desc (fun i : L r => a i) i, Category.assoc]
    exact (congrArg _ (comp_distTriang_mor_zero₁₂ _ hT)).trans comp_zero
  have hCs : ∀ s, r < s → ∀ m : ℤ, m ≤ 0 →
      Subsingleton ((restrictTo t (h s)).obj C ⟶ (restrictTo t (h s)).obj (G⟦m⟧)) := by
    intro s hs m hm
    obtain ⟨ih₁, ih₂, -⟩ := ih s hs
    refine ⟨fun x x' => sub_eq_zero.1 (eq_zero_of_map_comp_eq_zero (restrictTo t (h s)) hT
      (sub_add_cancel m 1) (hsum s _ (by omega)) _ ?_)⟩
    rcases hm.lt_or_eq with hm | rfl
    · exact (ih₁ m hm).allEq _ _
    · refine ih₂ _ fun i hi => ?_
      rw [← Functor.map_comp_assoc, hag ⟨i, hL r s hs.le hi⟩, Functor.map_zero, zero_comp]
  obtain ⟨h₁, h₂⟩ := subsingleton_restrictTo_of_lt hψ h hS r hC hCs
  have hker : ∀ m : ℤ, m ≤ 0 → ∀ x : (restrictTo t (h r)).obj V ⟶ (restrictTo t (h r)).obj (G⟦m⟧),
      (∀ i ∈ L r, (restrictTo t (h r)).map (a i) ≫ x = 0) → x = 0 := fun m hm x hx => by
    obtain ⟨y, rfl⟩ := exists_eq_map_comp (restrictTo t (h r)) hT x
      (hom_ext_map_sigma _ fun i => by rw [← Category.assoc, hι, hx i i.2, comp_zero])
    rw [(h₁ m hm).allEq y 0, comp_zero]
  refine ⟨fun m hm => ⟨fun x x' => sub_eq_zero.1 (hker m hm.le _ fun i _ =>
    (hdeg r i m hm).allEq _ _)⟩, hker 0 le_rfl, ?_⟩
  -- the morphism out of the sum extends to `V`
  obtain ⟨φ, hφ⟩ := exists_map_comp_eq (restrictTo t (h r)) hT
    (Sigma.desc fun i : L r => b i) (h₂ _ fun s hs => by
      obtain ⟨-, -, φ, hφ⟩ := ih s hs
      exact map_comp_shift_eq_zero (restrictTo t (h s)) hT _ φ (hom_ext_map_sigma _ fun i => by
        rw [← Category.assoc, hι, hφ, ← Functor.map_comp, Sigma.ι_desc]))
  refine ⟨φ, hext r φ fun i hi => ?_⟩
  rw [← hι r ⟨i, hi⟩, Category.assoc, hφ, ← Functor.map_comp, Sigma.ι_desc]

end SatakeTheory.Tori

end
