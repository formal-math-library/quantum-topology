/-
The state sum functor on the generators of the category of words.
-/
import Canon.Lemmas.Frobenius.OpenClosed.ComonHomOfMonHom
import Canon.Lemmas.Frobenius.OpenClosed.FunctorImage
import Canon.Lemmas.OpenClosedTFT.Relations.Knowledgeable
import Canon.Lemmas.OpenClosedTFT.WordFunctor

/-!
# The state sum functor on the generators

The functor of a knowledgeable Frobenius object `K` sends every planar generator of `2Cob^ext`
to the operation of `K` of the same name, so the image of the knowledgeable Frobenius object of
the interval and the circle is `K`.

## Main results

* `OpenClosedWord.PlanarGenerators.exists_functor`.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj OpenClosedTFT OpenClosedTFT.StateSum
open SymmetricWord
open OpenClosedTFT.SurfaceDatum (connected)

attribute [local instance] Functor.obj.instComonObj FrobeniusObj.map

universe w v u

noncomputable section

namespace OpenClosedWord

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [SymmetricCategory V]
  (K : KnowledgeableFrobenius V)

section Cycles

attribute [local instance 2000] Intervals.decEq Intervals.listFintype

/-- The boundary cycle of the multiplication of intervals. -/
theorem mulSucc_cycle :
    IsCycleList mulSucc [Sum.inl firstInterval, Sum.inl secondInterval, Sum.inr firstInterval] ∧
      [(Sum.inl firstInterval : HomIntervals (interval ⊗ interval) interval),
        Sum.inl secondInterval, Sum.inr firstInterval].Nodup ∧
      ∀ a, a ∈ [(Sum.inl firstInterval : HomIntervals (interval ⊗ interval) interval),
        Sum.inl secondInterval, Sum.inr firstInterval] :=
  ⟨show List.map _ _ = List.rotate _ 1 by decide, by decide, by
    rintro ((⟨⟨_⟩⟩ | (⟨⟨_⟩⟩ | ⟨⟨⟩⟩)) | (⟨⟨_⟩⟩ | ⟨⟨⟩⟩))
    exacts [.head _, .tail _ (.head _), .tail _ (.tail _ (.head _))]⟩

/-- A fixed interval is a boundary cycle of its own. -/
theorem isCycleList_one_singleton {α : Type} (x : α) : IsCycleList (1 : Equiv.Perm α) [x] := by
  simp [IsCycleList]

end Cycles

section Values

variable {ν : Type w} [DecidableEq ν] {X : ν → V}

/-- A word of one circle. -/
theorem wordArgs_circle (P : Circles [0] → Multi X K.C) (Q : Intervals [0] → Multi X K.A) :
    wordArgs K [0] P Q = Multi.map (ρ_ K.C).inv (P (Sum.inl ⟨rfl⟩)) := by
  rw [wordArgs, wordArgs, Multi.tensor_point, whiskerLeft_id, Category.comp_id]
  rfl

/-- A word of one interval. -/
theorem wordArgs_interval (P : Circles [1] → Multi X K.C) (Q : Intervals [1] → Multi X K.A) :
    wordArgs K [1] P Q = Multi.map (ρ_ K.A).inv (Q (Sum.inl ⟨rfl⟩)) := by
  rw [wordArgs, wordArgs, Multi.tensor_point, whiskerLeft_id, Category.comp_id]
  rfl

/-- A word of two circles. -/
theorem wordArgs_circles (P : Circles [0, 0] → Multi X K.C) (Q : Intervals [0, 0] → Multi X K.A) :
    wordArgs K [0, 0] P Q = Multi.map (K.C ◁ (ρ_ K.C).inv)
      (Multi.tensor (P (Sum.inl ⟨rfl⟩)) (P (Sum.inr (Sum.inl ⟨rfl⟩)))) := by
  rw [← Multi.tensor_map]
  exact congrArg (Multi.tensor _) (wordArgs_circle K _ _)

/-- A word of two intervals. -/
theorem wordArgs_intervals (P : Circles [1, 1] → Multi X K.C) (Q : Intervals [1, 1] → Multi X K.A) :
    wordArgs K [1, 1] P Q = Multi.map (K.A ◁ (ρ_ K.A).inv)
      (Multi.tensor (Q (Sum.inl ⟨rfl⟩)) (Q (Sum.inr (Sum.inl ⟨rfl⟩)))) := by
  rw [← Multi.tensor_map]
  exact congrArg (Multi.tensor _) (wordArgs_interval K _ _)

/-- The pairing of a word of one letter. -/
theorem wordPairing_single (a : Fin 2) :
    ((ρ_ (letterObj K a)).inv ⊗ₘ (ρ_ (letterObj K a)).inv) ≫ wordPairing K [a] =
      letterPairing K a := by
  rw [wordPairing_cons, show wordPairing K [] = (ρ_ (𝟙_ V)).hom from rfl]
  simp only [SymmetricWord.obj, braiding_tensorUnit_right]
  monoidal

/-- The pairing of two circles. -/
theorem map_pairing_circle (f g : Multi X K.C) :
    Multi.map (wordPairing K [0])
        (Multi.tensor (Multi.map (ρ_ K.C).inv f) (Multi.map (ρ_ K.C).inv g)) =
      counitC K (f * g) := by
  rw [Multi.map_tensor_map, Multi.map_map]
  refine (congrArg (Multi.map · _) (wordPairing_single K 0)).trans ?_
  rw [counitC, Multi.mul_def, Multi.map_map]
  rfl

/-- The pairing of two intervals. -/
theorem map_pairing_interval (f g : Multi X K.A) :
    Multi.map (wordPairing K [1])
        (Multi.tensor (Multi.map (ρ_ K.A).inv f) (Multi.map (ρ_ K.A).inv g)) =
      counitA K (f * g) := by
  rw [Multi.map_tensor_map, Multi.map_map]
  refine (congrArg (Multi.map · _) (wordPairing_single K 1)).trans ?_
  rw [counitA, Multi.mul_def, Multi.map_map]
  rfl

/-- The pairing with the empty word. -/
theorem map_pairing_nil (f : Multi X (𝟙_ V)) (P : Circles [] → Multi X K.C)
    (Q : Intervals [] → Multi X K.A) :
    Multi.map (wordPairing K []) (Multi.tensor f (wordArgs K [] P Q)) = f := by
  rw [wordArgs, Multi.tensor_point, Multi.map_map, whiskerLeft_id, Category.comp_id]
  exact (congrArg (Multi.map · f) (ρ_ (𝟙_ V)).inv_hom_id).trans (Multi.map_id f)

variable {γ α : Type} [Fintype γ] [Fintype α] (P : γ → Multi X K.C) (Q : α → Multi X K.A)

/-- The value of a planar surface without intervals. -/
theorem value_planar_circles [IsEmpty α] (σ : Equiv.Perm α) {M : List γ} (hM : M.Nodup)
    (hMall : ∀ c, c ∈ M) :
    value K (connected γ σ 0 0) P Q = counitC K (M.map P).prod := by
  classical
  let : Fintype (connected γ σ 0 0).Comp := inferInstanceAs (Fintype Unit)
  rw [value_eq]
  refine (Fintype.prod_unique _).trans (congrArg _ ?_)
  unfold componentValue
  rw [← prod_map_eq_cycleProd (cycleValue_rotate K Q) (Ls := []) (by simp) (by simp) (by simp)
    (by simp), ← List.prod_toFinset _ hM,
    show M.toFinset = Finset.univ from Finset.eq_univ_of_forall (by simp [hMall])]
  simp

/-- The value of a planar surface with one boundary cycle of intervals. -/
theorem value_planar_cycle (σ : Equiv.Perm α) {M : List γ} (hM : M.Nodup) (hMall : ∀ c, c ∈ M)
    {L : List α} (hL : IsCycleList σ L) (hne : L ≠ []) (hnd : L.Nodup) (hall : ∀ a, a ∈ L) :
    value K (connected γ σ 0 0) P Q =
      counitC K ((M.map P).prod * pull K (L.map Q).prod) := by
  classical
  let : Fintype (connected γ σ 0 0).Comp := inferInstanceAs (Fintype Unit)
  rw [value_eq]
  refine (Fintype.prod_unique _).trans (congrArg _ ?_)
  unfold componentValue
  rw [← prod_map_eq_cycleProd (cycleValue_rotate K Q) (Ls := [L]) (by simpa using hL)
    (by simpa using hne) (by simpa using hnd) (by simp [hall]), ← List.prod_toFinset _ hM,
    show M.toFinset = Finset.univ from Finset.eq_univ_of_forall (by simp [hMall])]
  simp

end Values

namespace PlanarGenerators

variable (G : PlanarGenerators)

/-- The multiplication of intervals goes to the multiplication. -/
theorem map_mulA : (stateSumFunctor K).map G.mulA = K.A ◁ (ρ_ K.A).hom ≫ μ[K.A] ≫ (ρ_ K.A).inv := by
  rw [stateSumFunctor_map K G.isPlanar_mulA]
  refine eval_eq K _ ?_
  have hc : IsEmpty (HomCircles (interval ⊗ interval) interval) := ⟨by
    rintro ((⟨⟨h⟩⟩ | (⟨⟨h⟩⟩ | ⟨⟨⟩⟩)) | (⟨⟨h⟩⟩ | ⟨⟨⟩⟩)) <;> exact absurd h (by decide)⟩
  change Multi.map (wordPairing K [1])
    (Multi.tensor (Multi.map _ (wordArgs K [1, 1] _ _)) (wordArgs K [1] _ _)) = _
  erw [wordArgs_interval K, wordArgs_intervals K, Multi.map_map]
  rw [← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp, ← Multi.map_map,
    ← Multi.mul_def, map_pairing_interval]
  erw [value_planar_cycle K _ _ mulSucc List.nodup_nil (fun c => hc.elim c) mulSucc_cycle.1
    (List.cons_ne_nil _ _) mulSucc_cycle.2.1 mulSucc_cycle.2.2, _root_.one_mul, counitC_pull]
  exact congrArg _ ((_root_.mul_assoc _ _ _).trans
    (congrArg _ (congrArg _ (_root_.mul_one _).symm)))

/-- The unit of the interval goes to the unit. -/
theorem map_oneA : (stateSumFunctor K).map G.oneA = η[K.A] ≫ (ρ_ K.A).inv := by
  rw [stateSumFunctor_map K G.isPlanar_oneA]
  refine eval_eq K _ ?_
  have hs : Subsingleton (HomIntervals (𝟙_ OpenClosedWord) interval) := ⟨by
    rintro (⟨⟨⟩⟩ | (⟨⟨_⟩⟩ | ⟨⟨⟩⟩)) (⟨⟨⟩⟩ | (⟨⟨_⟩⟩ | ⟨⟨⟩⟩))
    rfl⟩
  have hc : IsEmpty (HomCircles (𝟙_ OpenClosedWord) interval) := ⟨by
    rintro (⟨⟨⟩⟩ | (⟨⟨h⟩⟩ | ⟨⟨⟩⟩))
    exact absurd h (by decide)⟩
  change Multi.map (wordPairing K [1]) (Multi.tensor (Multi.map (η[K.A] ≫ (ρ_ K.A).inv)
    (Multi.point (𝟙 (𝟙_ V)))) (wordArgs K [1] _ _)) = _
  erw [wordArgs_interval K]
  rw [show Multi.map (η[K.A] ≫ (ρ_ K.A).inv) (Multi.point (𝟙 (𝟙_ V))) =
    Multi.map (ρ_ K.A).inv (1 : Multi (pieceObj K) K.A) by
      simp [Multi.one_def, Multi.point, Multi.map_ofList]
      exact congrArg _ (Category.id_comp _), map_pairing_interval, _root_.one_mul]
  erw [value_planar_cycle K _ _ 1 List.nodup_nil (fun c => hc.elim c) (L := [Sum.inr firstInterval])
    (isCycleList_one_singleton _) (List.cons_ne_nil _ _) (List.nodup_singleton _)
    (fun a => List.mem_singleton.2 (hs.elim a _)), _root_.one_mul, counitC_pull]
  exact congrArg _ (_root_.mul_one _).symm

/-- The counit of the interval goes to the counit. -/
theorem map_counitA : (stateSumFunctor K).map G.counitA = (ρ_ K.A).hom ≫ ε[K.A] := by
  rw [stateSumFunctor_map K G.isPlanar_counitA]
  refine eval_eq K _ ?_
  have hs : Subsingleton (HomIntervals interval (𝟙_ OpenClosedWord)) := ⟨by
    rintro ((⟨⟨_⟩⟩ | ⟨⟨⟩⟩) | ⟨⟨⟩⟩) ((⟨⟨_⟩⟩ | ⟨⟨⟩⟩) | ⟨⟨⟩⟩)
    rfl⟩
  have hc : IsEmpty (HomCircles interval (𝟙_ OpenClosedWord)) := ⟨by
    rintro ((⟨⟨h⟩⟩ | ⟨⟨⟩⟩) | ⟨⟨⟩⟩)
    exact absurd h (by decide)⟩
  change Multi.map (wordPairing K [])
    (Multi.tensor (Multi.map _ (wordArgs K [1] _ _)) (wordArgs K [] _ _)) = _
  erw [map_pairing_nil K, wordArgs_interval K, Multi.map_map]
  rw [Iso.inv_hom_id_assoc]
  erw [value_planar_cycle K _ _ 1 List.nodup_nil (fun c => hc.elim c) (L := [Sum.inl firstInterval])
    (isCycleList_one_singleton _) (List.cons_ne_nil _ _) (List.nodup_singleton _)
    (fun a => List.mem_singleton.2 (hs.elim a _)), _root_.one_mul, counitC_pull]
  exact congrArg _ (_root_.mul_one _).symm

/-- The multiplication of circles goes to the multiplication. -/
theorem map_mulC : (stateSumFunctor K).map G.mulC = K.C ◁ (ρ_ K.C).hom ≫ μ[K.C] ≫ (ρ_ K.C).inv := by
  rw [stateSumFunctor_map K G.isPlanar_mulC]
  refine eval_eq K _ ?_
  have : IsEmpty (HomIntervals (circle ⊗ circle) circle) := ⟨by
    rintro ((⟨⟨h⟩⟩ | (⟨⟨h⟩⟩ | ⟨⟨⟩⟩)) | (⟨⟨h⟩⟩ | ⟨⟨⟩⟩)) <;> exact absurd h (by decide)⟩
  change Multi.map (wordPairing K [0])
    (Multi.tensor (Multi.map _ (wordArgs K [0, 0] _ _)) (wordArgs K [0] _ _)) = _
  erw [wordArgs_circle K, wordArgs_circles K, Multi.map_map]
  rw [← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp, ← Multi.map_map,
    ← Multi.mul_def, map_pairing_circle]
  erw [value_planar_circles K _ _ _ (M := ([Sum.inl (Sum.inl ⟨rfl⟩),
    Sum.inl (Sum.inr (Sum.inl ⟨rfl⟩)), Sum.inr (Sum.inl ⟨rfl⟩)] :
      List (HomCircles (circle ⊗ circle) circle)))
    (List.nodup_cons.2 ⟨fun h => by rcases h with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩, List.nodup_cons.2
      ⟨fun h => by rcases h with _ | ⟨_, ⟨⟩⟩, List.nodup_singleton _⟩⟩) (by
      rintro ((⟨⟨_⟩⟩ | (⟨⟨_⟩⟩ | ⟨⟨⟩⟩)) | (⟨⟨_⟩⟩ | ⟨⟨⟩⟩))
      exacts [.head _, .tail _ (.head _), .tail _ (.tail _ (.head _))])]
  exact congrArg _ ((_root_.mul_assoc _ _ _).trans
    (congrArg _ (congrArg _ (_root_.mul_one _).symm)))

/-- The unit of the circle goes to the unit. -/
theorem map_oneC : (stateSumFunctor K).map G.oneC = η[K.C] ≫ (ρ_ K.C).inv := by
  rw [stateSumFunctor_map K G.isPlanar_oneC]
  refine eval_eq K _ ?_
  have : IsEmpty (HomIntervals (𝟙_ OpenClosedWord) circle) := ⟨by
    rintro (⟨⟨⟩⟩ | (⟨⟨h⟩⟩ | ⟨⟨⟩⟩))
    exact absurd h (by decide)⟩
  change Multi.map (wordPairing K [0]) (Multi.tensor (Multi.map (η[K.C] ≫ (ρ_ K.C).inv)
    (Multi.point (𝟙 (𝟙_ V)))) (wordArgs K [0] _ _)) = _
  erw [wordArgs_circle K]
  rw [show Multi.map (η[K.C] ≫ (ρ_ K.C).inv) (Multi.point (𝟙 (𝟙_ V))) =
    Multi.map (ρ_ K.C).inv (1 : Multi (pieceObj K) K.C) by
      simp [Multi.one_def, Multi.point, Multi.map_ofList]
      exact congrArg _ (Category.id_comp _), map_pairing_circle, _root_.one_mul]
  erw [value_planar_circles K _ _ _ (M := ([Sum.inr (Sum.inl ⟨rfl⟩)] :
      List (HomCircles (𝟙_ OpenClosedWord) circle))) (List.nodup_singleton _)
    (by rintro (⟨⟨⟩⟩ | (⟨⟨_⟩⟩ | ⟨⟨⟩⟩)); exact .head _)]
  exact congrArg _ (_root_.mul_one _).symm

/-- The counit of the circle goes to the counit. -/
theorem map_counitC : (stateSumFunctor K).map G.counitC = (ρ_ K.C).hom ≫ ε[K.C] := by
  rw [stateSumFunctor_map K G.isPlanar_counitC]
  refine eval_eq K _ ?_
  have : IsEmpty (HomIntervals circle (𝟙_ OpenClosedWord)) := ⟨by
    rintro ((⟨⟨h⟩⟩ | ⟨⟨⟩⟩) | ⟨⟨⟩⟩)
    exact absurd h (by decide)⟩
  change Multi.map (wordPairing K [])
    (Multi.tensor (Multi.map _ (wordArgs K [0] _ _)) (wordArgs K [] _ _)) = _
  erw [map_pairing_nil K, wordArgs_circle K, Multi.map_map]
  rw [Iso.inv_hom_id_assoc]
  erw [value_planar_circles K _ _ _ (M := ([Sum.inl (Sum.inl ⟨rfl⟩)] :
      List (HomCircles circle (𝟙_ OpenClosedWord)))) (List.nodup_singleton _)
    (by rintro ((⟨⟨_⟩⟩ | ⟨⟨⟩⟩) | ⟨⟨⟩⟩); exact .head _)]
  exact congrArg _ (_root_.mul_one _).symm

/-- The zipper goes to `ι`. -/
theorem map_ι : (stateSumFunctor K).map G.ι = (ρ_ K.C).hom ≫ K.ι ≫ (ρ_ K.A).inv := by
  rw [stateSumFunctor_map K G.isPlanar_ι]
  refine eval_eq K _ ?_
  have hs : Subsingleton (HomIntervals circle interval) := ⟨by
    rintro ((⟨⟨h⟩⟩ | ⟨⟨⟩⟩) | (⟨⟨_⟩⟩ | ⟨⟨⟩⟩)) ((⟨⟨h⟩⟩ | ⟨⟨⟩⟩) | (⟨⟨_⟩⟩ | ⟨⟨⟩⟩)) <;>
      first | rfl | exact absurd h (by decide)⟩
  change Multi.map (wordPairing K [1])
    (Multi.tensor (Multi.map _ (wordArgs K [0] _ _)) (wordArgs K [1] _ _)) = _
  erw [wordArgs_interval K, wordArgs_circle K, Multi.map_map]
  rw [Iso.inv_hom_id_assoc, ← Multi.map_map, map_pairing_interval]
  erw [value_planar_cycle K _ _ 1
    (M := ([Sum.inl (Sum.inl ⟨rfl⟩)] : List (HomCircles circle interval))) (List.nodup_singleton _)
    (by
      rintro ((⟨⟨_⟩⟩ | ⟨⟨⟩⟩) | (⟨⟨h⟩⟩ | ⟨⟨⟩⟩))
      exacts [.head _, absurd h (by decide)])
    (L := [Sum.inr firstInterval]) (isCycleList_one_singleton _) (List.cons_ne_nil _ _)
    (List.nodup_singleton _) (fun a => List.mem_singleton.2 (hs.elim a _))]
  erw [List.prod_singleton, List.prod_singleton]
  exact (counitC_mul_pull K _ _).symm

/-- The cozipper goes to `ι*`. -/
theorem map_ιStar : (stateSumFunctor K).map G.ιStar = (ρ_ K.A).hom ≫ K.ιStar ≫ (ρ_ K.C).inv := by
  rw [stateSumFunctor_map K G.isPlanar_ιStar]
  refine eval_eq K _ ?_
  have hs : Subsingleton (HomIntervals interval circle) := ⟨by
    rintro ((⟨⟨_⟩⟩ | ⟨⟨⟩⟩) | (⟨⟨h⟩⟩ | ⟨⟨⟩⟩)) ((⟨⟨_⟩⟩ | ⟨⟨⟩⟩) | (⟨⟨h⟩⟩ | ⟨⟨⟩⟩)) <;>
      first | rfl | exact absurd h (by decide)⟩
  change Multi.map (wordPairing K [0])
    (Multi.tensor (Multi.map _ (wordArgs K [1] _ _)) (wordArgs K [0] _ _)) = _
  erw [wordArgs_circle K, wordArgs_interval K, Multi.map_map]
  rw [Iso.inv_hom_id_assoc, ← Multi.map_map, map_pairing_circle]
  erw [value_planar_cycle K _ _ 1
    (M := ([Sum.inr (Sum.inl ⟨rfl⟩)] : List (HomCircles interval circle))) (List.nodup_singleton _)
    (by
      rintro ((⟨⟨h⟩⟩ | ⟨⟨⟩⟩) | (⟨⟨_⟩⟩ | ⟨⟨⟩⟩))
      exacts [absurd h (by decide), .head _])
    (L := [Sum.inl firstInterval]) (isCycleList_one_singleton _) (List.cons_ne_nil _ _)
    (List.nodup_singleton _) (fun a => List.mem_singleton.2 (hs.elim a _))]
  erw [List.prod_singleton, List.prod_singleton]
  exact congrArg _ (_root_.mul_comm _ _)

/-- **A functor with prescribed image**: for every knowledgeable Frobenius object `K` some
braided functor carries the interval and the circle to it. -/
theorem exists_functor : ∃ (F : OpenClosedWord ⥤ V) (_ : F.Braided)
    (eA : F.obj G.knowledgeable.A ≅ K.A) (eC : F.obj G.knowledgeable.C ≅ K.C),
    IsMonHom eA.hom ∧ IsComonHom eA.hom ∧ IsMonHom eC.hom ∧ IsComonHom eC.hom ∧
      F.map G.knowledgeable.ι ≫ eA.hom = eC.hom ≫ K.ι ∧
      F.map G.knowledgeable.ιStar ≫ eC.hom = eA.hom ≫ K.ιStar := by
  refine ⟨stateSumFunctor K, inferInstance, ρ_ K.A, ρ_ K.C, ?_⟩
  have hA : IsMonHom (M := (stateSumFunctor K).obj G.knowledgeable.A) (N := K.A) (ρ_ K.A).hom :=
    { one_hom := by
        change (𝟙 (𝟙_ V) ≫ (stateSumFunctor K).map G.oneA) ≫ (ρ_ K.A).hom = η[K.A]
        exact (congrArg (fun f => (𝟙 (𝟙_ V) ≫ f) ≫ (ρ_ K.A).hom) (map_oneA K G)).trans
          (by simp)
      mul_hom := by
        change ((SymmetricWord.append (letterObj K) [1] [1]).inv ≫
          (stateSumFunctor K).map G.mulA) ≫ (ρ_ K.A).hom = ((ρ_ K.A).hom ⊗ₘ (ρ_ K.A).hom) ≫ μ[K.A]
        rw [map_mulA, append_cons_inv, append_nil_left_inv]
        monoidal }
  have hC : IsMonHom (M := (stateSumFunctor K).obj G.knowledgeable.C) (N := K.C) (ρ_ K.C).hom :=
    { one_hom := by
        change (𝟙 (𝟙_ V) ≫ (stateSumFunctor K).map G.oneC) ≫ (ρ_ K.C).hom = η[K.C]
        exact (congrArg (fun f => (𝟙 (𝟙_ V) ≫ f) ≫ (ρ_ K.C).hom) (map_oneC K G)).trans
          (by simp)
      mul_hom := by
        change ((SymmetricWord.append (letterObj K) [0] [0]).inv ≫
          (stateSumFunctor K).map G.mulC) ≫ (ρ_ K.C).hom = ((ρ_ K.C).hom ⊗ₘ (ρ_ K.C).hom) ≫ μ[K.C]
        rw [map_mulC, append_cons_inv, append_nil_left_inv]
        monoidal }
  have hεA : (ρ_ K.A).hom ≫ ε[K.A] = (stateSumFunctor K).map G.counitA ≫ 𝟙 (𝟙_ V) := by
    rw [map_counitA]; exact (Category.comp_id _).symm
  have hεC : (ρ_ K.C).hom ≫ ε[K.C] = (stateSumFunctor K).map G.counitC ≫ 𝟙 (𝟙_ V) := by
    rw [map_counitC]; exact (Category.comp_id _).symm
  refine ⟨hA, isComonHom_of_isMonHom (X := (stateSumFunctor K).obj G.knowledgeable.A) (Y := K.A)
      (ρ_ K.A) hεA,
    hC, isComonHom_of_isMonHom (X := (stateSumFunctor K).obj G.knowledgeable.C) (Y := K.C)
      (ρ_ K.C) hεC, ?_, ?_⟩
  · change (stateSumFunctor K).map G.ι ≫ (ρ_ K.A).hom = (ρ_ K.C).hom ≫ K.ι
    exact (congrArg (fun f : K.C ⊗ 𝟙_ V ⟶ K.A ⊗ 𝟙_ V => f ≫ (ρ_ K.A).hom) (map_ι K G)).trans
      ((Category.assoc _ _ _).trans (congrArg _
        ((Category.assoc _ _ _).trans ((congrArg _ (ρ_ K.A).inv_hom_id).trans
          (Category.comp_id _)))))
  · change (stateSumFunctor K).map G.ιStar ≫ (ρ_ K.C).hom = (ρ_ K.A).hom ≫ K.ιStar
    exact (congrArg (fun f : K.A ⊗ 𝟙_ V ⟶ K.C ⊗ 𝟙_ V => f ≫ (ρ_ K.C).hom) (map_ιStar K G)).trans
      ((Category.assoc _ _ _).trans (congrArg _
        ((Category.assoc _ _ _).trans ((congrArg _ (ρ_ K.C).inv_hom_id).trans
          (Category.comp_id _)))))

end PlanarGenerators

end OpenClosedWord
