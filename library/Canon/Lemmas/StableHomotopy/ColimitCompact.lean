/-
Homotopy groups of the colimit of a sequence of closed embeddings of spectra.
-/
import Canon.Lemmas.StableHomotopy.Basic
import Canon.Lemmas.StableHomotopy.FiberComposite
import Canon.Lemmas.StableHomotopy.StabInjective
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Basic

/-!
# Colimits of closed embeddings

When the maps of a sequence of spectra are closed embeddings of T1 spaces, a compact subset of a
space of the colimit lies in the image of one stage.  Hence every class in a homotopy group of
the colimit comes from a stage, and a class of a stage that dies in the colimit dies at a later
stage; so the map of a stage into the colimit has trivial `π_j` of the fibre when all later maps
of the sequence do.
-/

open CategoryTheory Set Topology
open scoped unitInterval

universe u

namespace SequentialSpectrum

variable (F : ℕ → SequentialSpectrum.{u}) (f : ∀ m, F m ⟶ F (m + 1))

/-- The composite `F i ⟶ F (i + d)` of the maps of a sequence of spectra. -/
def toStage (i : ℕ) : ∀ d, F i ⟶ F (i + d)
  | 0 => 𝟙 _
  | d + 1 => toStage i d ≫ f (i + d)

theorem toStage_comp_colimitIncl (i d : ℕ) :
    toStage F f i d ≫ colimitIncl F f (i + d) = colimitIncl F f i := by
  induction d with
  | zero => exact Category.id_comp _
  | succ d ih =>
    exact (Category.assoc _ _ _).trans
      ((congrArg (toStage F f i d ≫ ·) (colimitIncl_comp F f (i + d))).trans ih)

variable {n : ℕ} (hf : ∀ m, IsClosedEmbedding (Hom.app (f m) n))
  (hT : ∀ m, T1Space ((F m).space n))
include hf

/-- The map of a stage into the colimit is a closed embedding on the spaces. -/
theorem isClosedEmbedding_colimitIncl_app (i : ℕ) :
    IsClosedEmbedding (Hom.app (colimitIncl F f i) n) := by
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap (map_continuous _)
    (colimitIncl_app_injective F f n (fun m => (hf m).injective) i) fun C hC => ?_
  let A := Hom.app (colimitIncl F f i) n '' C
  have hpre : ∀ j, Hom.app (colimitIncl F f j) n ⁻¹' A =
      Hom.app (f j) n ⁻¹' (Hom.app (colimitIncl F f (j + 1)) n ⁻¹' A) := fun j => by
    rw [← colimitIncl_comp F f j]
    rfl
  have hup : ∀ d, IsClosed (Hom.app (colimitIncl F f (i + d)) n ⁻¹' A) := by
    intro d
    induction d with
    | zero =>
      show IsClosed (Hom.app (colimitIncl F f i) n ⁻¹' A)
      rw [preimage_image_eq C (colimitIncl_app_injective F f n (fun m => (hf m).injective) i)]
      exact hC
    | succ d ih =>
      show IsClosed (Hom.app (colimitIncl F f (i + d + 1)) n ⁻¹' A)
      suffices e : Hom.app (colimitIncl F f (i + d + 1)) n ⁻¹' A =
          Hom.app (f (i + d)) n '' (Hom.app (colimitIncl F f (i + d)) n ⁻¹' A) by
        rw [e]
        exact (hf (i + d)).isClosedMap _ ih
      refine Set.ext fun y => ⟨?_, ?_⟩
      · rintro ⟨x, hx, e⟩
        refine ⟨Hom.app (toStage F f i d) n x, ⟨x, hx, ?_⟩,
          colimitIncl_app_injective F f n (fun m => (hf m).injective) (i + d + 1) ?_⟩
        · exact (congrArg (fun φ : F i ⟶ colimit F f => Hom.app φ n x)
            (toStage_comp_colimitIncl F f i d)).symm
        · refine Eq.trans ?_ e
          exact congrArg (fun φ : F i ⟶ colimit F f => Hom.app φ n x)
            (toStage_comp_colimitIncl F f i (d + 1))
      · rintro ⟨y, hy, rfl⟩
        rw [hpre (i + d)] at hy
        exact hy
  have hall : ∀ d j, j + d = i → IsClosed (Hom.app (colimitIncl F f j) n ⁻¹' A) := by
    intro d
    induction d with
    | zero =>
      intro j hj
      obtain rfl : j = i := hj
      exact hup 0
    | succ d ih =>
      intro j hj
      rw [hpre j]
      exact (ih (j + 1) (by omega)).preimage (map_continuous _)
  refine ⟨(isOpen_colimit_iff F f n _).2 fun j => ?_⟩
  rw [preimage_compl]
  refine IsClosed.isOpen_compl (self := ?_)
  rcases le_total i j with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    exact hup d
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
    exact hall d j hd.symm

omit hf in
/-- The images of the stages grow along the sequence. -/
theorem range_colimitIncl_app_mono {i j : ℕ} (h : i ≤ j) :
    range (Hom.app (colimitIncl F f i) n) ⊆ range (Hom.app (colimitIncl F f j) n) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rintro _ ⟨x, rfl⟩
  exact ⟨Hom.app (toStage F f i d) n x,
    congrArg (fun φ : F i ⟶ colimit F f => Hom.app φ n x) (toStage_comp_colimitIncl F f i d)⟩

include hT

/-- A compact subset of a space of the colimit lies in the image of one stage. -/
theorem exists_subset_range_colimitIncl {K : Set ((colimit F f).space n)} (hK : IsCompact K) :
    ∃ i, K ⊆ range (Hom.app (colimitIncl F f i) n) := by
  by_contra! h
  simp only [not_subset] at h
  choose x hxK hx using h
  have hcl : ∀ a, IsClosed (x '' Ici a) := fun a => by
    refine ⟨(isOpen_colimit_iff F f n _).2 fun j => ?_⟩
    rw [preimage_compl]
    have := hT j
    refine IsClosed.isOpen_compl (self := Set.Finite.isClosed ?_)
    refine Set.Finite.subset (((finite_Iio j).image x).preimage
      (isClosedEmbedding_colimitIncl_app F f hf j).injective.injOn) fun y => ?_
    rintro ⟨m, -, e⟩
    refine ⟨m, mem_Iio.2 (lt_of_not_ge fun hjm => hx m ?_), e⟩
    exact e ▸ range_colimitIncl_app_mono F f hjm ⟨y, rfl⟩
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun a => x '' Ici a) (fun a => image_mono (Ici_subset_Ici.2 a.le_succ))
    (fun a => nonempty_Ici.image x)
    (hK.of_isClosed_subset (hcl 0) (image_subset_iff.2 fun m _ => hxK m)) hcl
  obtain ⟨j, y, rfl⟩ := exists_colimitIncl_app_eq F f n z
  obtain ⟨m, hm, e⟩ := mem_iInter.1 hz j
  exact hx m (e ▸ range_colimitIncl_app_mono F f hm ⟨y, rfl⟩)

/-- A map of a compact space into a space of the colimit lifts to a stage after a given one. -/
theorem exists_lift_colimit {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (g : C(X, (colimit F f).space n)) (i : ℕ) :
    ∃ d, ∃ g' : C(X, (F (i + d)).space n),
      ∀ y, Hom.app (colimitIncl F f (i + d)) n (g' y) = g y := by
  obtain ⟨l, hl⟩ := exists_subset_range_colimitIncl F f hf hT (isCompact_range g.continuous)
  refine ⟨l, ?_⟩
  choose g' hg' using fun y => range_colimitIncl_app_mono F f (Nat.le_add_left l i) (hl ⟨y, rfl⟩)
  exact ⟨⟨g', (isClosedEmbedding_colimitIncl_app F f hf (i + l)).isInducing.continuous_iff.2
    (g.continuous.congr fun y => (hg' y).symm)⟩, hg'⟩

end SequentialSpectrum

namespace SequentialSpectrum

variable (F : ℕ → SequentialSpectrum.{u}) (f : ∀ m, F m ⟶ F (m + 1))
  (hf : ∀ m n, IsClosedEmbedding (Hom.app (f m) n)) (hT : ∀ m n, T1Space ((F m).space n))
include hf hT

/-- Every class of the colimit comes from a stage after a given one. -/
theorem exists_homotopyGroupMap_colimitIncl_eq (i : ℕ) (p : ℤ)
    (z : (colimit F f).homotopyGroup p) :
    ∃ d x, (colimitIncl F f (i + d)).homotopyGroupMap p x = z := by
  obtain ⟨j, z, rfl⟩ := homotopyGroupOf_surjective _ p z
  induction z using Quotient.inductionOn with
  | _ γ =>
    obtain ⟨d, g, hg⟩ := exists_lift_colimit F f (fun m => hf m _) (fun m => hT m _) γ.1 i
    have inj := (isClosedEmbedding_colimitIncl_app F f (fun m => hf m ((-p).toNat + 2 + j))
      (i + d)).injective
    have hb : ∀ y ∈ Cube.boundary _, g y = (F (i + d)).base _ := fun y hy => inj
      ((hg y).trans ((γ.2 y hy).trans ((colimitIncl F f (i + d)).app_base _).symm))
    exact ⟨d, (F (i + d)).homotopyGroupOf p j (Quotient.mk' ⟨g, hb⟩),
      (Hom.homotopyGroupMap_of _ _ _ _).trans
        (congrArg ((colimit F f).homotopyGroupOf p j)
          (congrArg Quotient.mk' (GenLoop.ext _ _ hg)))⟩

/-- A class of a stage that dies in the colimit dies at a later stage. -/
theorem exists_toStage_eq_one (i : ℕ) (p : ℤ) (x : (F i).homotopyGroup p)
    (hx : (colimitIncl F f i).homotopyGroupMap p x = 1) :
    ∃ d, (toStage F f i d).homotopyGroupMap p x = 1 := by
  obtain ⟨j, x, rfl⟩ := homotopyGroupOf_surjective _ p x
  obtain ⟨l, hjl, hl⟩ := (homotopyGroupOf_eq_one_iff _ p j _).1
    ((Hom.homotopyGroupMap_of _ _ _ _).symm.trans hx)
  rw [← Hom.mapHomotopyGroup_bonding] at hl
  rw [← homotopyGroupOf_bonding _ p hjl x]
  generalize (F i).bonding p.toNat ((-p).toNat + 2) j l hjl x = x' at hl ⊢
  induction x' using Quotient.inductionOn with
  | _ γ =>
    obtain ⟨H⟩ := Quotient.exact (hl.trans HomotopyGroup.one_def)
    obtain ⟨d, G, hG⟩ := exists_lift_colimit F f (fun m => hf m _) (fun m => hT m _)
      H.toContinuousMap i
    have inj := (isClosedEmbedding_colimitIncl_app F f (fun m => hf m ((-p).toNat + 2 + l))
      (i + d)).injective
    have hs : ∀ y, Hom.app (colimitIncl F f (i + d)) _ (Hom.app (toStage F f i d) _ (γ y)) =
        Hom.app (colimitIncl F f i) _ (γ y) := fun y =>
      congrArg (fun φ : F i ⟶ colimit F f => Hom.app φ _ (γ y)) (toStage_comp_colimitIncl F f i d)
    have hb := ((colimitIncl F f (i + d)).app_base ((-p).toNat + 2 + l)).symm
    have e : (toStage F f i d).mapHomotopyGroup ((-p).toNat + 2 + l) (p.toNat + 2 + l)
        (Quotient.mk _ γ) = 1 := by
      refine Eq.trans ?_ HomotopyGroup.one_def.symm
      refine Quotient.sound ⟨⟨⟨G, fun y => inj ?_, fun y => inj ?_⟩, fun t y hy => inj ?_⟩⟩
      · exact (hG (0, y)).trans ((H.apply_zero y).trans (hs y).symm)
      · exact (hG (1, y)).trans ((H.apply_one y).trans hb)
      · exact ((hG (t, y)).trans (H.eq_fst t hy)).trans (hs y).symm
    exact ⟨d, (Hom.homotopyGroupMap_of _ _ _ _).trans
      ((congrArg ((F (i + d)).homotopyGroupOf p l) e).trans (map_one _))⟩

/-- When the fibres of all the maps from the stage `i` on have trivial `π_p`, so has the fibre
of the map of the stage `i` into the colimit. -/
theorem subsingleton_homotopyGroup_fiber_colimitIncl (i : ℕ) (p : ℤ)
    (h : ∀ l, i ≤ l → Subsingleton ((fiber (f l)).homotopyGroup p)) :
    Subsingleton ((fiber (colimitIncl F f i)).homotopyGroup p) := by
  have hi : ∀ d, Function.Injective ((toStage F f i d).homotopyGroupMap p) ∧
      Function.Surjective ((toStage F f i d).homotopyGroupMap (p + 1)) := by
    intro d
    induction d with
    | zero =>
      exact ⟨fun a b e => ((Hom.homotopyGroupMap_id p a).symm.trans e).trans
        (Hom.homotopyGroupMap_id p b), fun a => ⟨a, Hom.homotopyGroupMap_id (p + 1) a⟩⟩
    | succ d ih =>
      have hd := h (i + d) (Nat.le_add_right i d)
      refine ⟨fun a b e => ih.1 ?_, fun c => ?_⟩
      · exact injective_homotopyGroupMap_of_subsingleton_fiber _ _ hd
          (((Hom.homotopyGroupMap_comp _ _ _ _).symm.trans e).trans
            (Hom.homotopyGroupMap_comp _ _ _ _))
      · obtain ⟨b, hb⟩ := surjective_homotopyGroupMap_of_subsingleton_fiber (f (i + d)) p hd c
        obtain ⟨a, rfl⟩ := ih.2 b
        exact ⟨a, (Hom.homotopyGroupMap_comp _ _ _ _).trans hb⟩
  refine subsingleton_homotopyGroup_fiber_of_injective_of_surjective _ p
    ((injective_iff_map_eq_one _).2 fun x hx => ?_) fun z => ?_
  · obtain ⟨d, hd⟩ := exists_toStage_eq_one F f hf hT i p x hx
    exact (hi d).1 (hd.trans (map_one _).symm)
  · obtain ⟨d, b, hb⟩ := exists_homotopyGroupMap_colimitIncl_eq F f hf hT i (p + 1) z
    obtain ⟨a, rfl⟩ := (hi d).2 b
    rw [← Hom.homotopyGroupMap_comp, toStage_comp_colimitIncl] at hb
    exact ⟨a, hb⟩

end SequentialSpectrum
