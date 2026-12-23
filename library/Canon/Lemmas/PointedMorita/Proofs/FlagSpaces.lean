import Canon.Lemmas.PointedMorita.Proofs.ConstructibleChains
import Canon.Lemmas.PointedMorita.Proofs.FlagAlgebras
import Canon.Lemmas.PointedMorita.Slabs

/-!
# Chains of algebras constructible for a flag

Let `ℝⁿ` be cut by hyperplanes perpendicular to the axes.  Among the chains of maps between
factorization algebras that are constructible for the hyperplanes, those of algebras that are
constructible for the flag form the part that is globular in the directions of space: over every
slab perpendicular to an axis that contains no hyperplane they come from chains for the
stratification without the hyperplanes perpendicular to the following axes.

## Main results

* `FactorizationHomology.areWeaklyEquivalent_flagPart`
-/

universe u

open CategoryTheory SSet Simplicial Opposite HigherCat InfinityCat TopologicalSpace Set

noncomputable section

namespace HigherCat

/-- The image of a full inclusion whose vertices are those of some path components. -/
theorem range_eq_componentsSubcomplex {A B : SSet.{u}} {i : A ⟶ B} (hi : IsFullInclusion i)
    {S : Set (π₀ B)} (h : ∀ b, b ∈ range (i.app (op ⦋0⦌)) ↔ π₀.mk b ∈ S) :
    Subcomplex.range i = componentsSubcomplex B S := by
  ext L s
  constructor
  · rintro ⟨t, rfl⟩ v
    exact (h _).1 ⟨vertex (n := L.unop) t v, NatTrans.naturality_apply i _ t⟩
  · intro hs
    refine Generation.mem_range_of_isFullInclusion hi s fun v => (h _).2 ?_
    rw [SimplexCategory.eq_const_of_zero v]
    exact hs _

end HigherCat

namespace FactorizationHomology

namespace Stratification

variable {n m : ℕ} {X Y : Stratification n m} {r : SegalGamma}
  {C : SymmetricMonoidalInfinityCategory.{u}} {A : nerve (OpenFam (Copies.{u} n r)) ⟶ C.total}

/-- An algebra that is constructible for some flats is so for the hyperplanes. -/
theorem IsConstructible.singletons {𝒯 : Set (Set (Fin n))} (hA : X.IsConstructible 𝒯 C A) :
    X.IsConstructible (range ({·})) C A := by
  rw [isConstructible_iff] at hA ⊢
  exact ⟨hA.1, fun s a b h => hA.2 s a b (h.of_singletons 𝒯)⟩

theorem range_cut_remove {D : Set (Fin n)} {d : Fin n} (hd : d ∉ D) :
    range ((X.remove D).cut d) = range (X.cut d) := by
  have h : X.removeIndex D (place m d) = X.index (place m d) :=
    X.removeIndex_of_notMem fun h => hd (place_injective.mem_set_image.1 h)
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨i, rfl⟩
    exact ⟨_, rfl⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨i.cast (congrArg SimplexCategory.len h).symm, rfl⟩

theorem notMem_range_cut_remove {D : Set (Fin n)} {d : Fin n} (hd : d ∈ D) (t : ℝ) :
    t ∉ range ((X.remove D).cut d) := by
  rintro ⟨i, -⟩
  exact absurd i.2 (by simp [remove, X.removeIndex_place hd])

/-- If there are no hyperplanes perpendicular to the axis `d`, an algebra that is constructible for
the flag stays constructible without the hyperplanes perpendicular to the following axes. -/
theorem IsConstructible.remove {d : Fin n} (h₀ : X.index (place m d) = ⦋0⦌)
    (hA : X.IsConstructible {T | IsLowerSet T} C A) :
    (X.remove (Ici d)).IsConstructible (range ({·})) C A := by
  rw [isConstructible_iff] at hA ⊢
  refine ⟨hA.1, fun s a b h => hA.2 s a b (h.lowerSets (d := d) ?_ fun e he =>
    (range_cut_remove (not_le.2 he)).ge)⟩
  rintro _ ⟨i, -⟩
  exact absurd i.2 (by simp [h₀])

/-- The values of an algebra on boxes that are preimages under a collapse map. -/
theorem inverts_comp_iff {a b a' b' : RnBox n} {s : Set (Fin r)} (f : X ⟶ Y)
    (ha : comap f a'.openSet.{u} = a.openSet) (hb : comap f b'.openSet.{u} = b.openSet)
    (hab : a' ≤ b') (hle : a ≤ b) : Inverts (C := C)
      ((opens n m).map (Quiver.Hom.op ((𝟙 r, f) : (r, X) ⟶ (r, Y))) ≫ A) s a' b' ↔
        Inverts A s a b := by
  have hs : {i | ∃ i' ∈ s, (FinPtd.ofGamma.{u}.map (𝟙 r) : Fin r → Option (Fin r)) i = some i'} =
      s := by
    ext i
    rw [FinPtd.ofGamma.map_id]
    exact ⟨fun ⟨i', h, h'⟩ => Option.some_injective _ h' ▸ h, fun h => ⟨i, h, rfl⟩⟩
  have hU {c c' : RnBox n} (hc : comap f c'.openSet.{u} = c.openSet) :
      preimage (𝟙 r) f (copies s c'.openSet) = copies s c.openSet :=
    (preimage_copies _ _ _ _).trans (congrArg₂ (copies · ·) hs hc)
  have key : ∀ {V V' W W' : Opens (Copies.{u} n r)} (_ : V = V') (_ : W = W') (h : V ≤ W)
      (h' : V' ≤ W'), ComposableArrows.mk₁ (OpenFam.single.map (homOfLE h)) =
        ComposableArrows.mk₁ (OpenFam.single.map (homOfLE h')) := by
    rintro _ _ _ _ rfl rfl _ _
    rfl
  have e := nerveMap_app_mk₁ (OpenFam.mapOpens (preimage (𝟙 r) f) (disjoint_preimage (𝟙 r) f))
    (OpenFam.single.map (homOfLE ((copies s).monotone (RnBox.openSet_mono hab))))
  have e' := congrArg (fun c => C.total.IsInvertibleEdge (A.app (op ⦋1⦌) c)) (e.trans
    (key (hU ha) (hU hb) ((preimage (𝟙 r) f).monotone ((copies s).monotone
      (RnBox.openSet_mono hab))) ((copies s).monotone (RnBox.openSet_mono hle))))
  exact ⟨fun h _ => e'.mp (h hab), fun h _ => e'.mpr (h hle)⟩

end Stratification

open Stratification

variable {n m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}} {h : IsSymmetricMonoidal (π.app (op (zeroIndex m)))}

/-- The objects of a chain over `y` that comes from a chain over `x`, read in the row at
`(0, …, 0)`. -/
theorem exists_chainObject_map_comp {𝒯 : Set (Set (Fin n))} (y : SegalGamma × Stratification n m) :
    ∃ v : (rowIndex n m ⋙ 𝒱).obj y ⟶ 𝒱.obj (op (zeroIndex m)), ∀ ⦃x⦄ (f : x ⟶ y)
      (M : ((factorizationSpaces π 𝒯 h).obj x) _⦋0⦌) (k)
      (A : (opens n m).obj (op x) ⟶ 𝒱.obj (op (zeroIndex m)))
      (_ : A ≫ 𝒱.map (toZero ((rowIndex n m).obj x).unop).op =
        chainObject M ((SSet.stdSimplex.map (f.2.index (Fin.castAdd m (Fin.last n)))).app _ k)),
      chainObject (((factorizationSpaces π 𝒯 h).map f).app _ M) k ≫ v =
        (opens n m).map f.op ≫ A := by
  let v : zeroIndex m ⟶ ((rowIndex n m).obj y).unop := fun _ => SimplexCategory.const _ _ 0
  refine ⟨𝒱.map v.op, fun x f M k A hA => ?_⟩
  have e : 𝒱.map (toZero ((rowIndex n m).obj x).unop).op ≫ (rowIndex n m ⋙ 𝒱).map f ≫ 𝒱.map v.op =
      𝟙 _ := by
    rw [Functor.comp_map, ← 𝒱.map_comp, ← 𝒱.map_comp, ← 𝒱.map_id]
    exact congrArg (fun g => 𝒱.map (Quiver.Hom.op g)) (hom_zeroIndex_ext _ _)
  rw [chainObject_map, ← hA]
  exact congrArg ((opens n m).map f.op ≫ A ≫ ·) e

/-- The objects of a liftable chain are constructible for the flag. -/
theorem chainObject_mem_of_liftable {r : SegalGamma} {X : Stratification n m}
    {M : ((factorizationSpaces π (range ({·})) h).obj (r, X)) _⦋0⦌}
    (hM : π₀.mk M ∈ liftableComponents (flagRefinement n m) (factorizationSpaces π _ h) (r, X))
    (k) : chainObject M k ∈ rowAlgebras π {T | IsLowerSet T} h (r, X) := by
  obtain ⟨A, hA, hAk⟩ := chainObject_mem M k
  refine ⟨A, hA.lowerSets fun s d lo hi a b hd hlo hhi hab hle => ?_, hAk⟩
  obtain ⟨j, hj⟩ := exists_region_of_forall_notMem (hlo.trans ((b.lo_lt_hi d).trans hhi)) hd
  obtain ⟨ρ, hρ, hρ', hρ''⟩ := exists_stretch (hlo.trans ((b.lo_lt_hi d).trans hhi))
  let f : X ⟶ X.remove {d} := expand d j ρ hρ fun x y h => hj (hρ' x y h)
  obtain ⟨a', b', hab', ha, hb, he⟩ := exists_comap_expand.{u} (hρ := hρ)
    (h := fun x y h => hj (hρ' x y h)) hρ'' hle hlo hhi
  let g := (X.remove {d}).ofRemove (Ici d)
  obtain ⟨c, hc⟩ := hM ((𝟙 r, f) : (r, X) ⟶ (r, X.remove {d}))
    ((𝟙 r, g) : (r, (X.remove {d}).remove (Ici d)) ⟶ (r, X.remove {d}))
    (.mk r _ d (X.removeIndex_place rfl))
  obtain ⟨N, rfl⟩ := π₀.mk_surjective c
  rw [mapπ₀_mk, mapπ₀_mk] at hc
  obtain ⟨θ, -, hθ⟩ : IsIso (f.index (Fin.castAdd m (Fin.last n))) :=
    isIso_index_expand fun h => d.2.ne' (congrArg Fin.val h)
  obtain ⟨k, rfl⟩ : ∃ k', (SSet.stdSimplex.map (f.index (Fin.castAdd m (Fin.last n)))).app _ k' =
      k :=
    ⟨(SSet.stdSimplex.map θ).app _ k, ConcreteCategory.congr_hom (NatTrans.congr_app
      ((CategoryTheory.Functor.map_comp _ _ _).symm.trans ((congrArg _ hθ).trans
        (CategoryTheory.Functor.map_id SSet.stdSimplex _))) (op ⦋0⦌)) k⟩
  obtain ⟨v, hv⟩ := exists_chainObject_map_comp (h := h) (𝒯 := range ({·})) (r, X.remove {d})
  have : Quasicategory (𝒱.obj (op (zeroIndex m))) := Operators.quasicategory_total ⟨_, _, h⟩
  let c : (nerve (OpenFam (Copies.{u} n r))) _⦋1⦌ := ComposableArrows.mk₁
    (OpenFam.single.map (homOfLE ((copies s).monotone (RnBox.openSet_mono hab'))))
  have key := isInvertibleEdge_chainObject_iff hc k v c
  obtain ⟨B, hB, hBk⟩ := chainObject_mem N
    ((SSet.stdSimplex.map (g.index (Fin.castAdd m (Fin.last n)))).app _ k)
  have e₁ := hv ((𝟙 r, g) : (r, (X.remove {d}).remove (Ici d)) ⟶ (r, X.remove {d})) N k B hBk
  have e₂ := hv ((𝟙 r, f) : (r, X) ⟶ (r, X.remove {d})) M k A hAk
  rw [e₁, e₂] at key
  refine (inverts_comp_iff (C := ⟨_, _, h⟩) f ha hb hab' hle).1 (fun _ => key.1 ?_) hle
  have e₃ := (congrArg (· ≫ B) (opens_map_eq_id.{u} r g fun _ => rfl)).trans (Category.id_comp B)
  refine (congrArg (fun φ : _ ⟶ 𝒱.obj (op (zeroIndex m)) =>
    SSet.IsInvertibleEdge _ (φ.app (op ⦋1⦌) c)) e₃).mpr
    ((isConstructible_iff.1 hB).2 s a' b' (meetSameFlats_singletons_iff.2 fun e i => ?_) hab')
  rcases lt_or_ge e d with hed | hed
  · obtain ⟨i', hi'⟩ : ((X.remove {d}).remove (Ici d)).cut e i ∈ range (X.cut e) := by
      rw [← range_cut_remove (D := {d}) hed.ne, ← range_cut_remove (not_le.2 hed)]
      exact ⟨i, rfl⟩
    rw [(he e hed.ne).1.1, (he e hed.ne).1.2, (he e hed.ne).2.1, (he e hed.ne).2.2]
    exact hi' ▸ hab e hed i'
  · exact absurd ⟨i, rfl⟩ (notMem_range_cut_remove hed _)

variable (n π h) in
/-- The inclusion of the chains of algebras that are constructible for the flag. -/
def flagInclusion : factorizationSpaces (n := n) π {T | IsLowerSet T} h ⟶
    factorizationSpaces π (range ({·})) h :=
  factorizationSpacesMap fun _ _ _ hA => hA.singletons

/-- The chains of algebras that are constructible for the flag form the liftable part. -/
theorem range_flagInclusion (x : SegalGamma × Stratification n m) :
    Subcomplex.range ((flagInclusion n π h).app x) = componentsSubcomplex _
      (liftableComponents (flagRefinement n m) (factorizationSpaces π (range ({·})) h) x) := by
  have hi : IsFullInclusion ((flagInclusion n π h).app x) :=
    isFullInclusion_factorizationSpacesMap _ x
  refine range_eq_componentsSubcomplex hi fun M =>
    ⟨?_, fun hM => (mem_range_factorizationSpacesMap_iff _ M).2 fun k =>
      chainObject_mem_of_liftable hM k⟩
  rintro ⟨M, rfl⟩ y z f g ⟨r, Y, d, h₀⟩
  obtain ⟨s, hs⟩ : ∃ s, s ≫ (factorizationSpaces π (range ({·})) h).map
      ((𝟙 r, Y.ofRemove (Ici d)) : (r, Y.remove (Ici d)) ⟶ (r, Y)) =
        (flagInclusion n π h).app (r, Y) :=
    exists_comp_factorizationSpaces_map _ (fun _ => rfl) (fun _ hA => hA.remove h₀) fun i hi =>
      Y.isIso_index_ofRemove fun ⟨e, _, he⟩ => hi.not_gt (he ▸ e.2)
  refine ⟨mapπ₀ ((factorizationSpaces π {T | IsLowerSet T} h).map f ≫ s) (π₀.mk M), ?_⟩
  rw [← mapπ₀_mk, ← mapπ₀_comp_apply, ← mapπ₀_comp_apply, Category.assoc, hs, NatTrans.naturality]

/-- **The chains of maps between factorization algebras that are constructible for the flag form the
part that is globular in the directions of space.**  So if an `(n + 1 + m)`-uple simplicial space
presents the algebras that are constructible for the hyperplanes, this part of it presents those
that are constructible for the flag. -/
theorem areWeaklyEquivalent_flagPart (Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m))
    (hY : CobordismProgram.AreWeaklyEquivalent
      ((𝟭 SegalGamma).prod (toIndex n m) ⋙ Functor.uncurry.obj Y)
        (factorizationSpaces π (range ({·})) h)) :
    CobordismProgram.AreWeaklyEquivalent ((𝟭 SegalGamma).prod (toIndex n m) ⋙
        Functor.uncurry.obj (Y ⋙ liftablePart (flagDegeneracy n)))
      (factorizationSpaces π {T | IsLowerSet T} h) := by
  let ι : (𝟭 SegalGamma).prod (toIndex n m) ⋙
      Functor.uncurry.obj (Y ⋙ liftablePart (flagDegeneracy n)) ⟶
        (𝟭 SegalGamma).prod (toIndex n m) ⋙ Functor.uncurry.obj Y :=
    Functor.whiskerLeft _ (Functor.uncurry.map (Functor.whiskerLeft Y (liftablePartι _)))
  have (x : SegalGamma × Stratification n m) : Mono (ι.app x) :=
    inferInstanceAs (Mono (componentsSubcomplex _ _).ι)
  have h₁ := areWeaklyEquivalent_liftablePart_of_range (W := flagRefinement n m) ι fun x => by
    rw [liftableComponents_uncurry (W := flagDegeneracy n) (toIndex n m)
      (fun _ _ _ => flagDegeneracy_of_flagRefinement) exists_flagRefinement Y x]
    exact Subfunctor.range_ι _
  have (x : SegalGamma × Stratification n m) : Mono ((flagInclusion n π h).app x) :=
    (isFullInclusion_factorizationSpacesMap _ x).mono
  have h₂ := areWeaklyEquivalent_liftablePart_of_range (flagInclusion n π h) range_flagInclusion
  exact (h₁.trans _ _ _ (areWeaklyEquivalent_liftablePart hY)).trans _ _ _ (h₂.symm _ _)

end FactorizationHomology
