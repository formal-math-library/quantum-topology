import Canon.Lemmas.CategoryTheory.FourierMukai.Convolution
import Canon.Lemmas.MainEquivalence.MovingDivisors.ModificationPairs

/-!
# Maps of bundles with given restrictions to a part

Let `U` be a part of the product of a curve with an affine scheme. A map between bundles over
algebras restricts to a given map on the part if the two agree at the points over the part.

## Main results

* `MainEquivalence.PartialBundle.restrictionMap_eq_comp_iff`: the criterion.
* `MainEquivalence.PartialBundle.exists_map_iff`: maps of bundles under a bundle on the part.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands
open AlgebraicGeometry.SchemeTorsor (MapOver)

/-- Points of the restriction of a torsor over a cartesian square. -/
theorem AlgebraicGeometry.SchemeTorsor.MapOver.exists_restrict_point {B : Scheme.{u}}
    {G V V' Y Y' W : Over B} [GrpObj G] {P : SchemeTorsor G Y} {Q : SchemeTorsor G Y'} {y : Y' ⟶ Y}
    (m : MapOver y Q P) {v : V ⟶ Y} {v' : V' ⟶ Y'} {g : V' ⟶ V} (h : IsPullback g v' v y)
    {z : W ⟶ Q.tot} {x : W ⟶ (P.pullback v).tot} (hzx : z ≫ m.hom = x ≫ P.pullbackFst v) :
    ∃ w : W ⟶ (Q.pullback v').tot, w ≫ Q.pullbackFst v' = z ∧ w ≫ (m.restrict g h.w).hom = x := by
  have h₁ : (x ≫ (P.pullback v).proj) ≫ v = (z ≫ Q.proj) ≫ y := by
    rw [Category.assoc, ← P.pullbackFst_proj, ← Category.assoc, ← hzx, Category.assoc,
      m.isPullback.w, Category.assoc]
  obtain ⟨a, ha₁, ha₂⟩ := h.exists_lift _ _ h₁
  obtain ⟨w, hw₁, hw₂⟩ := (Q.isPullback_pullbackFst v').exists_lift z a ha₂.symm
  refine ⟨w, hw₁, (P.isPullback_pullbackFst v).hom_ext ?_ ?_⟩
  · rw [Category.assoc, MapOver.restrict_hom_fst, reassoc_of% hw₁, hzx]
  · rw [Category.assoc, MapOver.restrict_hom_proj, reassoc_of% hw₂, ha₁]

namespace MainEquivalence

variable {k : CommRingCat.{u}} {S : CommAlgCat.{u} k} {U X G : Over (Spec k)} [GrpObj G]
  {p : U ⟶ (algSpec k).obj (op S)} (v : U ⟶ X)

/-- The part over a map of algebras is the inverse image. -/
theorem isPullback_familyPullbackToCurve {A B : CommAlgCat.{u} k} {f : S ⟶ A} {g : S ⟶ B}
    (m : A ⟶ B) (h : f ≫ m = g) : IsPullback (familyPullbackMap p m h) (familyPullbackToCurve v g)
      (familyPullbackToCurve v f) (X ◁ (algSpec k).map m.op) := by
  have h₂ : IsPullback (familyPullbackMap p m h) (familyPullbackToCurve v g ≫ snd X _)
      (familyPullbackToCurve v f ≫ snd X _) ((algSpec k).map m.op) := by
    rw [familyPullbackToCurve, familyPullbackToCurve, lift_snd, lift_snd]
    refine .of_right ?_ (familyPullbackMap_snd p m h) (IsPullback.of_hasPullback p _)
    rw [familyPullbackMap_fst, ← Functor.map_comp, ← op_comp, h]
    exact IsPullback.of_hasPullback _ _
  exact .of_bot h₂ (familyPullbackMap_toCurve v m h)
    (FourierMukai.isPullback_snd_whiskerLeft X _).flip

variable {v} {a b b' : BunPoint X G} {f₀ : S ⟶ a.algebra} {f : S ⟶ b.algebra} {f' : S ⟶ b'.algebra}

/-- A map of bundles on the part is a composite if it is one at the points of two bundles to which
they map. -/
theorem PartialBundle.eq_comp_iff {A B B' : PartialBundle p G} (χ : A ⟶ B) (ν : B ⟶ B')
    (l : A ⟶ B') (e : l.map = χ.map ≫ ν.map) {E F F' Y : Over (Spec k)} {r : A.torsor.tot ⟶ E}
    {s : B.torsor.tot ⟶ F} {s' : B'.torsor.tot ⟶ F'} {n : F' ⟶ F} {m : F' ⟶ E} {q : E ⟶ Y}
    {c : familyPullback p A.base ⟶ Y} (hr : IsPullback r A.torsor.proj q c)
    (h : l.torsor.hom ≫ r = s' ≫ m) (h' : ν.torsor.hom ≫ s = s' ≫ n)
    (hw : ∀ {W : Over (Spec k)} (z : W ⟶ F') (x : W ⟶ B.torsor.tot), z ≫ n = x ≫ s →
      ∃ w : W ⟶ B'.torsor.tot, w ≫ s' = z ∧ w ≫ ν.torsor.hom = x) :
    l = χ ≫ ν ↔ ∀ {W : Over (Spec k)} (z : W ⟶ F') (x : W ⟶ B.torsor.tot), z ≫ n = x ≫ s →
      z ≫ m = x ≫ χ.torsor.hom ≫ r := by
  have hc : (χ ≫ ν).torsor.hom = ν.torsor.hom ≫ χ.torsor.hom := rfl
  refine ⟨fun hl {W} z x hzx => ?_, fun hl => Hom.ext e (hr.hom_ext ?_ ?_)⟩
  · obtain ⟨w, rfl, rfl⟩ := hw z x hzx
    rw [Category.assoc, ← h, hl, hc, Category.assoc, Category.assoc]
  · rw [h, hl s' ν.torsor.hom h'.symm, hc, Category.assoc]
  · exact SatakeTheory.MainEquivalence.partialBundle_hom_proj e

/-- **Maps of bundles that restrict to a given map on the part**, in terms of points. -/
theorem PartialBundle.restrictionMap_eq_comp_iff
    (χ : restriction (p := p) v a f₀ ⟶ restriction v b f) (n : b ⟶ b') (h : f ≫ n.map = f')
    (l : a ⟶ b') (h' : f₀ ≫ l.map = f') (e : l.map = χ.map ≫ n.map) :
    restrictionMap v l h' = χ ≫ restrictionMap v n h ↔ ∀ {W : Over (Spec k)}
      (z : W ⟶ b'.torsor.tot) (x : W ⟶ (b.torsor.pullback (familyPullbackToCurve v f)).tot),
        z ≫ n.torsor.hom = x ≫ b.torsor.pullbackFst _ →
          z ≫ l.torsor.hom = x ≫ χ.torsor.hom ≫ a.torsor.pullbackFst _ := by
  have key := eq_comp_iff χ (restrictionMap v n h) (restrictionMap v l h') e
    (a.torsor.isPullback_pullbackFst _) (restrictionMap_hom_fst v l h')
    (restrictionMap_hom_fst v n h) fun z x hzx => by
      have h₁ := n.torsor.exists_restrict_point (isPullback_familyPullbackToCurve v n.map h) hzx
      obtain ⟨c, hc⟩ : ∃ c, c = @CategoryStruct.comp.{u, u + 1} := ⟨_, rfl⟩
      rw [← hc] at h₁ ⊢
      exact id h₁
  obtain ⟨c, hc⟩ : ∃ c, c = @CategoryStruct.comp.{u, u + 1} := ⟨_, rfl⟩
  rw [← hc] at key ⊢
  exact id key

/-- **Maps of bundles under a bundle on the part** are the maps of torsors that agree with a given
map `χ` on the part. -/
theorem PartialBundle.exists_map_iff {b₀ : PartialBundle p G} {α : b₀ ⟶ restriction v a f₀}
    {α' : b₀ ⟶ restriction v b' f'} {χ : restriction (p := p) v a f₀ ⟶ restriction v b f}
    {n : b ⟶ b'} {h : f ≫ n.map = f'} (hα : α ≫ χ ≫ restrictionMap v n h = α')
    {i : a.algebra ⟶ b.algebra} (hi : χ.map = i) :
    (∃ (l : a ⟶ b') (hl : f₀ ≫ l.map = f'), l.map = i ≫ n.map ∧ α ≫ restrictionMap v l hl = α') ↔
      ∃ θ : MapOver (X ◁ (algSpec k).map n.map.op ≫ X ◁ (algSpec k).map i.op) b'.torsor a.torsor,
        ∀ {W : Over (Spec k)} (z : W ⟶ b'.torsor.tot)
          (x : W ⟶ (b.torsor.pullback (familyPullbackToCurve v f)).tot),
            z ≫ n.torsor.hom = x ≫ b.torsor.pullbackFst _ →
              z ≫ θ.hom = x ≫ χ.torsor.hom ≫ a.torsor.pullbackFst _ := by
  have hw : X ◁ (algSpec k).map n.map.op ≫ X ◁ (algSpec k).map i.op =
      X ◁ (algSpec k).map (i ≫ n.map).op := by
    rw [op_comp, Functor.map_comp, MonoidalCategory.whiskerLeft_comp]
  constructor
  · rintro ⟨⟨m, t⟩, hl, e, hl'⟩
    obtain rfl : m = i ≫ n.map := e
    have key : restrictionMap v ⟨i ≫ n.map, t⟩ hl = χ ≫ restrictionMap v n h :=
      ((partialBundles p G).existsUnique_factor α α' (i ≫ n.map) (congrArg Hom.map hl')).unique
        ⟨rfl, hl'⟩ ⟨congrArg (· ≫ n.map) hi, hα⟩
    exact ⟨⟨t.hom, (congrArg (IsPullback t.hom _ _) hw).mpr t.isPullback, t.act_hom⟩,
      (restrictionMap_eq_comp_iff χ n h _ hl (congrArg (· ≫ n.map) hi.symm)).1 key⟩
  · rintro ⟨θ, hθ⟩
    let l : a ⟶ b' := ⟨i ≫ n.map, ⟨θ.hom, hw ▸ θ.isPullback, θ.act_hom⟩⟩
    have hl : f₀ ≫ l.map = f' := (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ n.map) ((congrArg (f₀ ≫ ·) hi.symm).trans χ.base_map)).trans h)
    have key := (restrictionMap_eq_comp_iff χ n h l hl (congrArg (· ≫ n.map) hi.symm)).2 hθ
    exact ⟨l, hl, rfl, (congrArg (α ≫ ·) key).trans hα⟩

end MainEquivalence

end
