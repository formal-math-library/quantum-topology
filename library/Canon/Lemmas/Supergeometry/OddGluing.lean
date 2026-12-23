import Canon.Lemmas.Supergeometry.HomCover
import Canon.Lemmas.Supergeometry.OddLine

/-!
# Gluing functions and isometries of odd lines

Functions, isometries of the odd line and morphisms from an odd line are determined by their
restrictions to the members of an open cover of the parameters; functions and isometries can be
glued.
-/

open TopologicalSpace Set

noncomputable section

universe u

namespace Supermanifold

open SuperCommAlgebra (ThetaPair OddIsometry)

variable {M R R' S T : Supermanifold.{u}}

theorem incl_onGlobal (U : Opens T.space) (a : T.functions ⊤) :
    (T.incl U).onGlobal a = T.restrict le_top a :=
  T.restrict_restrict _ _ a

theorem inclusion_onGlobal {U V : Opens T.space} (h : U ≤ V) (a : (T.sub V).functions ⊤) :
    (T.inclusion h).onGlobal a =
      T.restrict (by rintro _ ⟨x, -, rfl⟩; exact ⟨⟨x.1, h x.2⟩, trivial, rfl⟩) a :=
  (congrArg (T.restrict _) (T.restrict_restrict _ _ a)).trans (T.restrict_restrict _ _ a)

theorem subImage_top_le {U V : Opens S.space} (h : V ≤ U) : subImage (⊤ : Opens V) ≤ U := by
  rintro _ ⟨x, -, rfl⟩
  exact h x.2

/-- Functions on the members of an open cover of `U` that agree on the overlaps come from exactly
one function on `U`. -/
theorem existsUnique_restrict_subImage {ι : Type u} {U : Opens S.space} {V : ι → Opens S.space}
    (hVU : ∀ i, V i ≤ U) (hV : ∀ x ∈ U, ∃ i, x ∈ V i) (a : ∀ i, (S.sub (V i)).functions ⊤)
    (h : ∀ i j, (S.inclusion (inf_le_left : V i ⊓ V j ≤ V i)).onGlobal (a i) =
      (S.inclusion inf_le_right).onGlobal (a j)) :
    ∃! b : S.functions U, ∀ i, S.restrict (subImage_top_le (hVU i)) b = a i :=
  existsUnique_glue (M := S) (W := fun i => subImage (⊤ : Opens (V i))) (fun i => _)
    (fun x hx => (hV x hx).imp fun i hi => ⟨⟨x, hi⟩, trivial, rfl⟩) a fun i j => by
      have hO : subImage (⊤ : Opens (V i)) ⊓ subImage (⊤ : Opens (V j)) ≤
          subImage (⊤ : Opens (V i ⊓ V j : Opens S.space)) := by
        rintro _ ⟨⟨x, -, rfl⟩, ⟨y, -, hy⟩⟩
        exact ⟨⟨x.1, x.2, hy ▸ y.2⟩, trivial, rfl⟩
      have e := congrArg (S.restrict hO) ((inclusion_onGlobal inf_le_left _).symm.trans
        ((h i j).trans (inclusion_onGlobal inf_le_right _)))
      exact (S.restrict_restrict hO _ _).symm.trans (e.trans (S.restrict_restrict hO _ _))

/-- Functions on the members of an open cover that agree on the overlaps come from exactly one
function. -/
theorem existsUnique_onGlobal_incl {ι : Type u} {V : ι → Opens S.space} (hV : ∀ x, ∃ i, x ∈ V i)
    (a : ∀ i, (S.sub (V i)).functions ⊤)
    (h : ∀ i j, (S.inclusion (inf_le_left : V i ⊓ V j ≤ V i)).onGlobal (a i) =
      (S.inclusion inf_le_right).onGlobal (a j)) :
    ∃! b : S.functions ⊤, ∀ i, (S.incl (V i)).onGlobal b = a i :=
  (existsUnique_congr fun b => forall_congr' fun i => by rw [incl_onGlobal]).2
    (existsUnique_restrict_subImage (fun _ => le_top) (fun x _ => hV x) a h)

/-- Functions that agree on open sets that cover are equal. -/
theorem eq_of_onGlobal_incl {a b : S.functions ⊤} (h : ∀ x, ∃ V : Opens S.space, x ∈ V ∧
    (S.incl V).onGlobal a = (S.incl V).onGlobal b) : a = b :=
  eq_of_locally_eq fun x _ => by
    obtain ⟨V, hx, e⟩ := h x
    exact ⟨subImage (⊤ : Opens V), le_top, ⟨⟨x, hx⟩, trivial, rfl⟩,
      (incl_onGlobal V a).symm.trans (e.trans (incl_onGlobal V b))⟩

/-- Isometries of the odd line over the members of an open cover that agree on the overlaps come
from exactly one isometry. -/
theorem existsUnique_oddIsometry_of_cover {ι : Type u} {V : ι → Opens S.space}
    (hV : ∀ x, ∃ i, x ∈ V i) (g : ∀ i, OddIsometry ((S.sub (V i)).functions ⊤))
    (h : ∀ i j, (g i).map (S.inclusion (inf_le_left : V i ⊓ V j ≤ V i)).onGlobal =
      (g j).map (S.inclusion inf_le_right).onGlobal) :
    ∃! k : OddIsometry (S.functions ⊤), ∀ i, k.map (S.incl (V i)).onGlobal = g i := by
  have loc {a b : S.functions ⊤} (e : ∀ i, (S.incl (V i)).onGlobal a = (S.incl (V i)).onGlobal b) :
      a = b := eq_of_onGlobal_incl fun x => (hV x).elim fun i hi => ⟨V i, hi, e i⟩
  obtain ⟨s, hs, -⟩ := existsUnique_onGlobal_incl hV (fun i => (g i).sign)
    fun i j => congrArg OddIsometry.sign (h i j)
  obtain ⟨t, ht, -⟩ := existsUnique_onGlobal_incl hV (fun i => (g i).translation)
    fun i j => congrArg OddIsometry.translation (h i j)
  refine ⟨.ofParts s t (loc fun i => ?_) (loc fun i => ?_) (loc fun i => ?_),
    fun i => OddIsometry.ext (hs i) (ht i), fun k hk => OddIsometry.ext (loc fun i => ?_)
      (loc fun i => ?_)⟩
  · rw [(S.incl (V i)).onGlobal.map_parity, hs, (g i).parity_sign]
  · refine (map_mul (S.incl (V i)).onGlobal.toAlgHom _ _).trans ?_
    exact (congrArg₂ (· * ·) (hs i) (hs i)).trans ((g i).sign_mul_sign.trans
      (map_one (S.incl (V i)).onGlobal.toAlgHom).symm)
  · rw [(S.incl (V i)).onGlobal.map_parity, ht, (g i).parity_translation]
    exact ((map_neg (S.incl (V i)).onGlobal.toAlgHom _).trans (congrArg Neg.neg (ht i))).symm
  · exact (congrArg OddIsometry.sign (hk i)).trans (hs i).symm
  · exact (congrArg OddIsometry.translation (hk i)).trans (ht i).symm

theorem oddLineMap_one_pullback (f : Hom R' R) (V : Opens R.space) (x : (oddLine R).functions V) :
    (oddLineMap f 1).pullback V x = (f.pullback V).adjoinOdd x :=
  (congrArg (fun g => OddIsometry.substitute g _) (OddIsometry.map_identity _)).trans
    (OddIsometry.substitute_one _)

theorem incl_oddLine (W : Opens T.space) : (oddLine T).incl W = oddLineMap (T.incl W) 1 :=
  Hom.ext_of_pullback rfl fun V a => by
    refine Eq.trans ?_ ((oddLine (T.sub W)).restrict_refl _ _).symm
    exact (oddLineMap_one_pullback (T.incl W) V a).symm

/-- Morphisms from an odd line that are equal over the members of an open cover are equal. -/
theorem oddLine_hom_ext_of_cover {k k' : Hom (oddLine T) M} (h : ∀ t, ∃ W : Opens T.space, t ∈ W ∧
    k.comp (oddLineMap (T.incl W) 1) = k'.comp (oddLineMap (T.incl W) 1)) : k = k' := by
  choose W hW e using h
  have e' (t) : k.comp ((oddLine T).incl (W t)) = k'.comp ((oddLine T).incl (W t)) := by
    rw [incl_oddLine]
    exact e t
  exact (existsUnique_hom_of_cover (M := oddLine T) (O := W) (fun t => ⟨t, hW t⟩)
    (fun t => k'.comp ((oddLine T).incl (W t))) fun t t' => congrArg k'.comp
      ((incl_comp_inclusion (M := oddLine T) inf_le_left).trans
        (incl_comp_inclusion (M := oddLine T) inf_le_right).symm)).unique e' fun t => rfl

theorem comp_oddLineMap_one (ψ : Hom (oddLine S) M) (r : Hom T S) (g : OddIsometry (T.functions ⊤))
    (i : Hom R T) : (ψ.comp (oddLineMap r g)).comp (oddLineMap i 1) =
      ψ.comp (oddLineMap (r.comp i) (g.map i.onGlobal)) :=
  congrArg ψ.comp ((oddLineMap_comp _ _ _ _).trans (congrArg _ (mul_one _)))

end Supermanifold

end
