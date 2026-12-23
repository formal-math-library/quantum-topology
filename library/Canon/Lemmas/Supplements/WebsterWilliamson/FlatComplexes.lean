import Canon.Lemmas.Algebra.Homology.DerivedCategory.TopTriangle
import Canon.Lemmas.MicrolocalSheaf.KInjectiveHom
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Levelwise.AcyclicObjects

/-!
# Bounded complexes of flat objects

Let `Φ` be a class of objects of an abelian category, such that every object is a quotient of one in
`Φ`. Think of the flat modules. A map from a bounded complex of objects in `Φ` to a complex of
objects without higher extensions is homotopic to zero, if it is zero in the derived category. A
bounded complex is isomorphic to a complex of objects in `Φ` in the same degrees, if it has no maps
to the objects without higher extensions in lower degrees.

## Main results

* `Supplements.nonempty_homotopy_of_Q_map_eq_zero`: the homotopy.
* `Supplements.exists_iso_Q_obj`: the complex of objects in `Φ`.
* `Supplements.eq_zero_of_singleFunctor`: the maps to the complexes with cohomology in a class.
-/

open CategoryTheory Limits Abelian DerivedCategory FurtherNotions.WebsterWilliamson
open CochainComplex.HomComplex (Cochain δ δ_v δ_add)
open HomologicalComplex (cyclesMap cyclesMap_i homologyMap isZero_single_obj_X mkHomFromSingle
  mkHomFromSingle_f single singleObjXSelf)

universe w w' v u

noncomputable section

namespace Supplements

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- A map from a bounded complex is homotopic to zero, if the maps from its terms to the cycles of
the target factor through the differential. -/
theorem nonempty_homotopy_zero {K L : CochainComplex A ℤ} (a b : ℤ) [K.IsStrictlyGE a]
    [K.IsStrictlyLE b] (h : ∀ (i : ℤ) (g : K.X i ⟶ L.X i), g ≫ L.d i (i + 1) = 0 →
      ∃ g' : K.X i ⟶ L.X (i - 1), g' ≫ L.d (i - 1) i = g) (f : K ⟶ L) :
    Nonempty (Homotopy f 0) := by
  have key (n : ℕ) : ∃ α : Cochain K L (-1), ∀ i, b - n < i →
      (δ (-1) 0 α).v i i (add_zero i) = f.f i := by
    induction n with
    | zero => exact ⟨0, fun i hi ↦ (K.isZero_of_isStrictlyLE b i (by simpa using hi)).eq_of_src _ _⟩
    | succ n ih =>
      obtain ⟨α, hα⟩ := ih
      obtain ⟨i, hi⟩ : ∃ i : ℤ, b - n = i := ⟨_, rfl⟩
      have h₁ := hα (i + 1) (by lia)
      rw [δ_v (-1) 0 (neg_add_cancel 1) α (i + 1) (i + 1) (add_zero _) i (i + 2) (by lia) (by lia)]
        at h₁
      obtain ⟨g, hg⟩ := h i (f.f i - (δ (-1) 0 α).v i i (add_zero i)) (by
        rw [δ_v (-1) 0 (neg_add_cancel 1) α i i (add_zero _) (i - 1) (i + 1) (by lia) (by lia),
          Preadditive.sub_comp, f.comm, ← h₁]
        simp)
      refine ⟨α + Cochain.single g (-1), fun j hj ↦ ?_⟩
      rw [δ_add, Cochain.add_v]
      obtain rfl | hj := eq_or_ne j i
      · rw [δ_v (-1) 0 (neg_add_cancel 1) (Cochain.single g (-1)) j j (add_zero _) (j - 1) (j + 1)
          (by lia) (by lia), Cochain.single_v, Cochain.single_v_eq_zero _ _ _ _ _ (by lia), hg]
        simp
      · rw [δ_v (-1) 0 (neg_add_cancel 1) (Cochain.single g (-1)) j j (add_zero _) (j - 1) (j + 1)
          (by lia) (by lia), Cochain.single_v_eq_zero _ _ _ _ _ hj,
            Cochain.single_v_eq_zero _ _ _ _ _ (by lia), hα j (by lia)]
        simp
  obtain ⟨α, hα⟩ := key (b - a + 1).toNat
  refine ⟨(Cochain.equivHomotopy f 0).symm ⟨α, Cochain.ext₀ _ _ fun i ↦ ?_⟩⟩
  obtain hi | hi := lt_or_ge i a
  · exact (K.isZero_of_isStrictlyGE a i hi).eq_of_src _ _
  · simp [hα i (by lia)]

/-- A map of complexes that is surjective in a degree, from which the differentials vanish, is
surjective on the cohomology. -/
theorem epi_homologyMap {K L : CochainComplex A ℤ} (f : K ⟶ L) {i : ℤ} [Epi (f.f i)]
    (hK : K.d i (i + 1) = 0) (hL : L.d i (i + 1) = 0) : Epi (homologyMap f i) := by
  have := K.isIso_iCycles i (i + 1) (by simp) hK
  have := L.isIso_iCycles i (i + 1) (by simp) hL
  have h₁ : cyclesMap f i = (K.iCycles i ≫ f.f i) ≫ inv (L.iCycles i) :=
    (IsIso.eq_comp_inv _).2 (cyclesMap_i f i)
  have : Epi (cyclesMap f i) := by
    rw [h₁]
    infer_instance
  exact epi_of_epi_fac (f := K.homologyπ i) (h := cyclesMap f i ≫ L.homologyπ i) (by simp)

variable [HasDerivedCategory.{w} A]

/-- A map from a complex in degrees at most `n` to a complex in degree `n` is a map of complexes. -/
theorem exists_Q_map_eq {X Y : CochainComplex A ℤ} (n : ℤ) [X.IsStrictlyLE n] [Y.IsStrictlyLE n]
    [Y.IsStrictlyGE n] (f : Q.obj X ⟶ Q.obj Y) : ∃ g : X ⟶ Y, Q.map g = f := by
  obtain ⟨Z, _, _, g, s, hs, rfl⟩ := left_fac_of_isStrictlyLE_of_isStrictlyGE n n f
  obtain ⟨V, ⟨e⟩⟩ := CochainComplex.exists_iso_single Y n
  obtain ⟨W, ⟨e'⟩⟩ := CochainComplex.exists_iso_single Z n
  obtain ⟨m, hm⟩ := (single A (.up ℤ) n).map_surjective (e.inv ≫ s ≫ e'.hom)
  have h₁ : IsIso ((singleFunctor A n).map m) := by
    have : IsIso (Q.map ((single A (.up ℤ) n).map m)) := by
      rw [hm, Functor.map_comp, Functor.map_comp]
      infer_instance
    exact this
  have h₂ : IsIso m := isIso_of_reflects_iso m (singleFunctor A n)
  have h₃ : s = e.hom ≫ (single A (.up ℤ) n).map m ≫ e'.inv := by simp [hm]
  have : IsIso s := by
    rw [h₃]
    infer_instance
  exact ⟨g ≫ inv s, by rw [Functor.map_comp, Functor.map_inv]⟩

/-- An object of the derived category with cohomology in degrees at most `n` receives a map from an
object of a class in degree `n` that is surjective on the cohomology in this degree. -/
theorem exists_epi_homologyFunctor_map {Φ : ObjectProperty A}
    (hΦ : ∀ X, ∃ (V : A) (p : V ⟶ X), Epi p ∧ Φ V) (K : DerivedCategory A) (n : ℤ) [K.IsLE n] :
    ∃ (V : A) (s : (singleFunctor A n).obj V ⟶ K), Φ V ∧
      ∀ i, n ≤ i → Epi ((homologyFunctor A i).map s) := by
  obtain ⟨L, _, ⟨e⟩⟩ := K.exists_iso_Q_obj_of_isLE n
  have hL (i j : ℤ) (hi : n ≤ i) (hj : i + 1 = j) : L.d i j = 0 :=
    (L.isZero_of_isStrictlyLE n j (by lia)).eq_of_tgt _ _
  obtain ⟨V, q, hq, hV⟩ := hΦ (L.X n)
  let s : (CochainComplex.singleFunctor A n).obj V ⟶ L :=
    mkHomFromSingle q fun k hk ↦ by rw [hL n k le_rfl hk, comp_zero]
  refine ⟨V, Q.map s ≫ e.inv, hV, fun i hi ↦ ?_⟩
  have : Epi (s.f i) := by
    obtain rfl | hi := hi.eq_or_lt
    · exact (mkHomFromSingle_f q _ : s.f n = _) ▸
        epi_comp' (inferInstanceAs (Epi (singleObjXSelf (.up ℤ) n V).hom)) hq
    · exact ⟨fun _ _ _ ↦ (L.isZero_of_isStrictlyLE n i hi).eq_of_src _ _⟩
  have := epi_homologyMap s (i := i) rfl (hL i _ hi rfl)
  have h : (homologyFunctor A i).map (Q.map s) =
      (homologyFunctorFactors A i).hom.app _ ≫ homologyMap s i ≫
        (homologyFunctorFactors A i).inv.app L :=
    (NatIso.naturality_2 (homologyFunctorFactors A i) s).symm
  have : Epi ((homologyFunctor A i).map (Q.map s)) :=
    h ▸ epi_comp' inferInstance (epi_comp' this
      (inferInstanceAs (Epi ((homologyFunctorFactors A i).app L).inv)))
  exact ((homologyFunctor A i).map_comp (Q.map s) e.inv).symm ▸
    epi_comp' this inferInstance

/-- Let `Φ` be the objects without higher extensions by the objects in `T`. A complex in the degrees
from `a` to `a + n` is isomorphic to a complex of objects in `Φ` in the same degrees, if it has no
maps to the objects in `T` in degrees below `a`. -/
theorem exists_iso_Q_obj {Φ T : ObjectProperty A} [Φ.IsClosedUnderIsomorphisms] [Φ.ContainsZero]
    (hb : ∀ {X Y : A}, Φ X → Φ Y → Φ (X ⊞ Y))
    (hΦ : ∀ X, ∃ (V : A) (p : V ⟶ X), Epi p ∧ Φ V)
    (h₁ : ∀ {V}, Φ V → ∀ {W}, T W → ∀ {i j : ℤ}, i < j →
      ∀ f : (singleFunctor A j).obj V ⟶ (singleFunctor A i).obj W, f = 0)
    (h₂ : ∀ {V} (j : ℤ), (∀ W, T W →
      ∀ f : (singleFunctor A j).obj V ⟶ (singleFunctor A (j - 1)).obj W, f = 0) → Φ V)
    (a : ℤ) (n : ℕ) (K : DerivedCategory A) [K.IsGE a] [K.IsLE (a + n)]
    (hK : ∀ W, T W → ∀ i < a, ∀ f : K ⟶ (singleFunctor A i).obj W, f = 0) :
    ∃ P : CochainComplex A ℤ, P.IsStrictlyGE a ∧ P.IsStrictlyLE (a + n) ∧ (∀ i, Φ (P.X i)) ∧
      Nonempty (K ≅ Q.obj P) := by
  have hs {V : A} (hV : Φ V) (j i : ℤ) : Φ (((CochainComplex.singleFunctor A j).obj V).X i) := by
    obtain rfl | hi := eq_or_ne i j
    · exact Φ.prop_of_iso (singleObjXSelf (.up ℤ) i V).symm hV
    · exact Φ.prop_of_isZero (isZero_single_obj_X _ _ _ _ hi)
  induction n generalizing K with
  | zero =>
    have : K.IsLE a := by simpa using ‹K.IsLE (a + (0 : ℕ))›
    obtain ⟨V, ⟨e⟩⟩ := K.exists_iso_singleFunctor_obj_of_isGE_of_isLE a
    have hV : Φ V := h₂ a fun W hW f ↦
      (cancel_epi e.hom).1 ((hK W hW _ (by lia) _).trans comp_zero.symm)
    exact ⟨(CochainComplex.singleFunctor A a).obj V, inferInstance, by
      rw [Nat.cast_zero, add_zero]
      infer_instance, hs hV a, ⟨e⟩⟩
  | succ n ih =>
    have hn : a + ↑(n + 1) = a + n + 1 := by push_cast; ring
    have hK' : K.IsLE (a + n + 1) := hn ▸ ‹K.IsLE _›
    rw [hn]
    obtain ⟨V, s, hV, hs'⟩ := exists_epi_homologyFunctor_map hΦ K (a + n + 1)
    obtain ⟨C, g, h, hT⟩ := Pretriangulated.distinguished_cocone_triangle s
    have h₀ (i : ℤ) (hi : i < a + n ∨ a + n < i) : Epi ((homologyFunctor A i).map g) :=
      (HomologySequence.epi_homologyMap_mor₂_iff _ hT i (i + 1)).2 (IsZero.eq_of_tgt
        (hi.elim (fun hi ↦ isZero_of_isGE ((singleFunctor A (a + n + 1)).obj V) _ _
          (add_lt_add_left hi 1)) (fun hi ↦ isZero_of_isLE ((singleFunctor A (a + n + 1)).obj V) _ _
            (add_lt_add_left hi 1))) _ _)
    have hC (i : ℤ) (hi : i < a ∨ a + n < i) : IsZero ((homologyFunctor A i).obj C) := by
      have := h₀ i (hi.imp_left (by lia))
      obtain hi | hi := hi
      · exact (isZero_of_isGE K a i hi).of_epi ((homologyFunctor A i).map g)
      · have h₃ := (HomologySequence.epi_homologyMap_mor₁_iff _ hT i).1 (hs' i (by lia))
        exact (IsZero.iff_id_eq_zero _).2 ((cancel_epi ((homologyFunctor A i).map g)).1
          ((congrArg (· ≫ _) h₃).trans (zero_comp.trans comp_zero.symm)))
    have : C.IsGE a := (isGE_iff _ _).2 fun i hi ↦ hC i (.inl hi)
    have : C.IsLE (a + n) := (isLE_iff _ _).2 fun i hi ↦ hC i (.inr hi)
    let e := ((singleFunctors A).shiftIso 1 (a + n) (a + n + 1) (add_comm _ _)).app V
    obtain ⟨P, _, _, hP, ⟨i⟩⟩ := ih C fun W hW i hi f ↦ by
      obtain ⟨f', rfl⟩ := Pretriangulated.Triangle.yoneda_exact₃ _ hT f (hK W hW i hi _)
      have : f' = 0 := (cancel_epi e.inv).1
        ((h₁ hV hW (by lia) (e.inv ≫ f')).trans comp_zero.symm)
      exact (congrArg (_ ≫ ·) this).trans comp_zero
    obtain ⟨φ, hφ⟩ := exists_Q_map_eq (Y := (CochainComplex.singleFunctor A (a + n)).obj V) (a + n)
      (i.inv ≫ h ≫ e.hom)
    let t := Pretriangulated.isoTriangleOfIso₁₂ _ _
      (Pretriangulated.rot_of_distTriang _ (Pretriangulated.rot_of_distTriang _ hT))
        (mappingCone_triangle_distinguished φ) i e
          ((congrArg (i.hom ≫ ·) hφ).trans (i.hom_inv_id_assoc _)).symm
    have := CochainComplex.isStrictlyGE_mappingCone φ a (a + n) (a - 1)
    have : (CochainComplex.mappingCone φ).IsStrictlyLE (a + n) :=
      (CochainComplex.isStrictlyLE_iff _ _).2 fun j hj ↦
        (CochainComplex.mappingCone.isZero_X_iff φ j).2
          ⟨P.isZero_of_isStrictlyLE (a + n) _ (by lia),
            CochainComplex.isZero_of_isStrictlyLE _ (a + n) j hj⟩
    exact ⟨(CochainComplex.mappingCone φ)⟦(-1 : ℤ)⟧,
      CochainComplex.isStrictlyGE_shift _ (a - 1) _ _ (by lia),
      CochainComplex.isStrictlyLE_shift _ (a + n) _ _ (by lia), fun j ↦
        Φ.prop_of_iso (HomologicalComplex.homotopyCofiber.XIsoBiprod φ (j + -1) _ rfl).symm
          (hb (hP _) (hs hV _ _)),
      ⟨(shiftShiftNeg K (1 : ℤ)).symm ≪≫ (shiftFunctor _ (-1 : ℤ)).mapIso
        (Pretriangulated.Triangle.π₃.mapIso t) ≪≫ ((Q.commShiftIso (-1 : ℤ)).app _).symm⟩⟩

/-- A complex with cohomology in degrees at least `a` has no maps to injective objects in lower
degrees. -/
theorem eq_zero_of_injective (K : DerivedCategory A) {i a : ℤ} (hi : i < a) [K.IsGE a] {J : A}
    [Injective J] (f : K ⟶ (singleFunctor A i).obj J) : f = 0 := by
  obtain ⟨L, _, ⟨e⟩⟩ := K.exists_iso_Q_obj_of_isGE a
  have (n : ℤ) : Injective (((CochainComplex.singleFunctor A i).obj J).X n) := by
    obtain rfl | hn := eq_or_ne n i
    · exact .of_iso (singleObjXSelf (.up ℤ) n J).symm inferInstance
    · exact (isZero_single_obj_X _ _ _ _ hn).injective
  have := CochainComplex.isKInjective_of_injective ((CochainComplex.singleFunctor A i).obj J) i
  obtain ⟨φ, hφ⟩ := Q_map_surjective_of_isKInjective L ((CochainComplex.singleFunctor A i).obj J)
    (e.inv ≫ f)
  have : φ = 0 := by
    ext n
    obtain hn | hn := lt_or_ge n a
    · exact (L.isZero_of_isStrictlyGE a n hn).eq_of_src _ _
    · exact (isZero_single_obj_X _ _ _ _ (by lia)).eq_of_tgt _ _
  exact (cancel_epi e.inv).1 (hφ.symm.trans ((congrArg Q.map this).trans
    ((Functor.map_zero _ _ _).trans comp_zero.symm)))

section

variable {P : ObjectProperty A} [P.IsClosedUnderIsomorphisms] [P.ContainsZero]

/-- An object with bounded cohomology and without maps to the objects in `P`, in all degrees, has no
maps to the bounded below complexes with cohomology in `P`. -/
theorem eq_zero_of_singleFunctor {K : DerivedCategory A} (b : ℤ) [K.IsLE b]
    (hK : ∀ W, P W → ∀ (i : ℤ) (f : K ⟶ (singleFunctor A i).obj W), f = 0) {N : DerivedCategory A}
    {c : ℤ} (hc : N.IsGE c) (hN : ∀ i, P ((homologyFunctor A i).obj N)) (f : K ⟶ N) : f = 0 := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, b < c + n := ⟨(b + 1 - c).toNat, by lia⟩
  induction n generalizing N c with
  | zero => exact TStructure.t.zero f b c (by simpa using hn)
  | succ n ih =>
    obtain ⟨X, Y, g, h, d, hT, hX, hY, hg, hh⟩ := exists_triangle_truncation N c
    have h₀ := ih hY (fun i ↦ by
      obtain hi | hi := le_or_gt i c
      · exact P.prop_of_isZero (isZero_of_isGE Y (c + 1) i (by lia))
      · have := hh i hi
        exact P.prop_of_iso (asIso ((homologyFunctor A i).map h)) (hN i)) (f ≫ h) (by lia)
    obtain ⟨f', rfl⟩ := Pretriangulated.Triangle.coyoneda_exact₂ _ hT f h₀
    have : X.IsGE c := (isGE_iff _ _).2 fun i hi ↦
      have := hg i hi.le
      (isZero_of_isGE N c i hi).of_iso (asIso ((homologyFunctor A i).map g))
    obtain ⟨W, ⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE X c
    have := hg c le_rfl
    have hW : P W := P.prop_of_iso ((asIso ((homologyFunctor A c).map g)).symm ≪≫
      (homologyFunctor A c).mapIso e ≪≫ (singleFunctorCompHomologyFunctorIso A c).app W) (hN c)
    have : f' = 0 := (cancel_mono e.hom).1 ((hK W hW c _).trans zero_comp.symm)
    exact (congrArg (· ≫ _) this).trans zero_comp

end

section

variable [HasExt.{w'} A]

/-- The extensions of degree `n` are the maps between objects whose degrees differ by `n`. -/
theorem forall_ext_eq_zero_iff {V W : A} {n : ℕ} {i j : ℤ} (h : i + n = j) :
    (∀ x : Ext V W n, x = 0) ↔
      ∀ f : (singleFunctor A j).obj V ⟶ (singleFunctor A i).obj W, f = 0 := by
  let e : ((singleFunctor A j).obj V)⟦j⟧ ≅ (singleFunctor A 0).obj V :=
    ((singleFunctors A).shiftIso j 0 j (add_zero j)).app V
  let e' : ((singleFunctor A i).obj W)⟦j⟧ ≅ ((singleFunctor A 0).obj W)⟦(n : ℤ)⟧ :=
    (shiftFunctor _ j).mapIso (((singleFunctors A).shiftIso (-i) i 0 (by lia)).symm.app W) ≪≫
      (shiftFunctorAdd' _ (-i) j n (by lia)).symm.app _
  refine ⟨fun hx f ↦ ?_, fun hf x ↦ ?_⟩
  · obtain ⟨x, hx'⟩ := Ext.homAddEquiv.surjective (e.inv ≫ f⟦j⟧' ≫ e'.hom)
    rw [hx x, map_zero] at hx'
    refine (shiftFunctor (DerivedCategory A) j).map_injective ?_
    rw [Functor.map_zero, ← cancel_epi e.inv, ← cancel_mono e'.hom, Category.assoc]
    exact hx'.symm.trans (by simp)
  · obtain ⟨f, hf'⟩ := (shiftFunctor (DerivedCategory A) j).map_surjective
      (e.hom ≫ Ext.homAddEquiv x ≫ e'.inv)
    rw [hf f, Functor.map_zero] at hf'
    refine Ext.homAddEquiv.injective ?_
    rw [map_zero, ← cancel_epi e.hom, ← cancel_mono e'.inv, Category.assoc]
    exact hf'.symm.trans (by simp)

variable {Φ : ObjectProperty A}
  (hΦ : ∀ X, ∃ (V : A) (p : V ⟶ X), Epi p ∧ Φ V)

omit [HasDerivedCategory.{w} A] in
include hΦ in
/-- The maps from the objects in `Φ` to an acyclic complex of objects without higher extensions. -/
theorem exists_comp_d_eq {L : CochainComplex A ℤ} (a : ℤ) [L.IsStrictlyGE a] (hL : L.Acyclic)
    (hL' : ∀ i, extAcyclic Φ (L.X i)) {V : A} (hV : Φ V) {i : ℤ} (g : V ⟶ L.X i)
    (hg : g ≫ L.d i (i + 1) = 0) : ∃ g' : V ⟶ L.X (i - 1), g' ≫ L.d (i - 1) i = g := by
  obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by simp⟩
  have h : (𝟭 A).IsAcyclicClass (extAcyclic Φ) := isAcyclicClass_extAcyclic fun X Y f hf ↦ by
    obtain ⟨V, p, hp, hV⟩ := hΦ Y
    obtain ⟨b, hb⟩ := hf V hV p
    exact epi_of_epi_fac hb
  obtain ⟨g', hg'⟩ := exists_comp_eq_of_extAcyclic (Functor.IsAcyclicClass.shortExact_cycles hL i)
    (h.cycles a hL hL' i) hV (L.liftCycles g (i + 1 + 1) (by simp) hg)
  rw [add_sub_cancel_right]
  refine ⟨g', ?_⟩
  rw [← L.toCycles_i, ← Category.assoc]
  exact (congrArg (· ≫ _) hg').trans (by simp)

variable [EnoughInjectives A]

include hΦ in
/-- Let `P` be a bounded complex of objects in `Φ`, and let `Y` be a bounded below complex of
objects without higher extensions of the objects in `Φ`. A map from `P` to `Y` is homotopic to zero,
if it is zero in the derived category. -/
theorem nonempty_homotopy_of_Q_map_eq_zero {P Y : CochainComplex A ℤ} (a b c : ℤ)
    [P.IsStrictlyGE a] [P.IsStrictlyLE b] [Y.IsStrictlyGE c] (hP : ∀ i, Φ (P.X i))
    (hY : ∀ i, extAcyclic Φ (Y.X i)) {f : P ⟶ Y} (hf : DerivedCategory.Q.map f = 0) :
    Nonempty (Homotopy f 0) := by
  obtain ⟨J, j, hj, hJ, hJa⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective (K := Y) c
  have := CochainComplex.isKInjective_of_injective J c
  have h₁ : (HomotopyCategory.quotient A _).map (f ≫ j) = 0 :=
    (DerivedCategory.Q_map_eq_zero_iff_of_isKInjective _).1 (by
      rw [Functor.map_comp, hf, zero_comp])
  have h : (𝟭 A).IsAcyclicClass (extAcyclic Φ) := isAcyclicClass_extAcyclic fun X Y f hf ↦ by
    obtain ⟨V, p, hp, hV⟩ := hΦ Y
    obtain ⟨b, hb⟩ := hf V hV p
    exact epi_of_epi_fac hb
  have := CochainComplex.isStrictlyGE_mappingCone j c c (c - 1)
  have hc := (CochainComplex.quasiIso_iff_acyclic_mappingCone j).1 inferInstance
  have hc' (i : ℤ) : extAcyclic Φ ((CochainComplex.mappingCone j).X i) :=
    h.of_iso (HomologicalComplex.homotopyCofiber.XIsoBiprod j i (i + 1) rfl).symm
      (h.biprod (hY _) (h.of_injective _))
  have := P.isStrictlyGE_shift a 1 (a - 1) (by lia)
  have := P.isStrictlyLE_shift b 1 (b - 1) (by lia)
  let q := HomotopyCategory.quotient A (.up ℤ)
  obtain ⟨g, hg⟩ := Pretriangulated.Triangle.coyoneda_exact₁ _
    (HomotopyCategory.mappingCone_triangleh_distinguished j)
      ((CategoryTheory.shiftFunctor _ (1 : ℤ)).map (q.map f)) ((Functor.map_comp _ _ _).symm.trans
        ((congrArg _ ((q.map_comp f j).symm.trans h₁)).trans (Functor.map_zero _ _ _)))
  obtain ⟨g', hg'⟩ := q.map_surjective ((q.commShiftIso (1 : ℤ)).hom.app P ≫ g)
  have h₀ : q.map g' = 0 := (HomotopyCategory.quotient_map_eq_zero_iff _).2
    (nonempty_homotopy_zero (K := P⟦(1 : ℤ)⟧) (L := CochainComplex.mappingCone j) (a - 1) (b - 1)
      (fun _ ↦ exists_comp_d_eq hΦ (c - 1) hc hc' (hP _)) g')
  have h₂ : g = 0 := (cancel_epi ((q.commShiftIso (1 : ℤ)).hom.app P)).1
    (hg'.symm.trans (h₀.trans comp_zero.symm))
  exact (HomotopyCategory.quotient_map_eq_zero_iff f).1
    ((CategoryTheory.shiftFunctor _ (1 : ℤ)).map_injective
      (hg.trans ((congrArg (· ≫ _) h₂).trans (zero_comp.trans (Functor.map_zero _ _ _).symm))))

end

end Supplements
