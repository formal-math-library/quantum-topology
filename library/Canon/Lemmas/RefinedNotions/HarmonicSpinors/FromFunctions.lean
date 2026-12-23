import Canon.Lemmas.RefinedNotions.HarmonicSpinors.Local
import Canon.Lemmas.RefinedNotions.HarmonicSpinors.OddFunctions
import Canon.Lemmas.Supergeometry.OddLocal
import Canon.Lemmas.Supergeometry.OpenEmbeddings

/-!
# Harmonic spinors are odd functions up to constants

## Main results

* `RefinedNotions.HarmonicSpinor.surjective_ofFunction`: over an open set with a frame every harmonic
  spinor is the spinor of an odd function on the family.
* `RefinedNotions.HarmonicSpinor.ofFunction_eq_zero_iff`: the spinor of an odd function is zero exactly
  if the function is constant along the fibres.
-/

open TopologicalSpace Set

noncomputable section

universe u

namespace RefinedNotions

open Supermanifold OddFamily SuperCommAlgebra

variable {S T T' : Supermanifold.{u}} {Y : OddFamily S} {U : Opens S.space} {k : ℕ}

/-- A line in the family over an open set of parameters is an open embedding. -/
theorem isOpenEmbeddingOn_line (e : Isometry (S.incl U) (line (S.sub U)) Y) :
    e.map.IsOpenEmbeddingOn ⊤ :=
  e.isOpenEmbeddingOn (isOpenEmbeddingOn_incl U) fun t t' h => Subtype.ext <|
    (congrArg (fun k : Hom (oddLine (S.sub U)) S => k t) e.proj_comp).symm.trans
      ((congrArg Y.proj h).trans
        (congrArg (fun k : Hom (oddLine (S.sub U)) S => k t') e.proj_comp))

/-- The image of a line in the family. -/
def lineImage (e : Isometry (S.incl U) (line (S.sub U)) Y) : Opens Y.total.space :=
  ⟨range e.map, (isOpenEmbeddingOn_line e).isOpenEmbedding.isOpen_range⟩

theorem top_le_lineImage (e : Isometry (S.incl U) (line (S.sub U)) Y) :
    ⊤ ≤ Opens.comap e.map.toContinuousMap (lineImage e) := fun t _ => mem_range_self t

/-- A function on a line in the family comes from a unique function on its image. -/
theorem bijective_pullTo_lineImage (e : Isometry (S.incl U) (line (S.sub U)) Y) :
    Function.Bijective (e.map.pullTo (top_le_lineImage e)) := by
  have hb := (isOpenEmbeddingOn_line e).bijective_pullback (V := lineImage e) subset_rfl
  have hr {M : Supermanifold.{u}} {V : Opens M.space} (h : ⊤ ≤ V) :
      Function.Bijective (M.restrict h) := by
    obtain rfl : V = ⊤ := top_le_iff.1 h
    exact (congrArg Function.Bijective (funext (M.restrict_refl ⊤))).mpr Function.bijective_id
  exact (hr (M := oddLine (S.sub U)) (top_le_lineImage e)).comp hb

/-- Over an open set with a frame the functions on the family are the tuples of functions on the
lines of the frame. -/
theorem bijective_pullTo_frame (φ₀ : Y.Frame (S.sub U) k) (hb : φ₀.base = S.incl U)
    (h : φ₀.IsOver U) : Function.Bijective fun (a : Y.total.functions (partOver Y U)) i =>
      (φ₀.map i).map.pullTo (HarmonicSpinor.top_le_partOver (φ₀.map i) h) a := by
  obtain ⟨⟨b, m⟩, u⟩ := φ₀
  obtain rfl : b = S.incl U := hb
  have hp (i t) : Y.proj ((m i).map t) = t.1 :=
    congrArg (fun k : Hom (oddLine (S.sub U)) S => k t) (m i).proj_comp
  have hW (i : ULift.{u} (Fin k)) : lineImage (m i.down) ≤ partOver Y U := by
    rintro _ ⟨t, rfl⟩
    exact (congrArg (· ∈ U) (hp i.down t)).mpr t.2
  have hU : ∀ y ∈ partOver Y U, ∃ i : ULift.{u} (Fin k), y ∈ lineImage (m i.down) := fun y hy =>
    let ⟨i, hi, _⟩ := u ⟨Y.proj y, hy⟩ y rfl
    ⟨⟨i⟩, _, hi⟩
  have key (a : Y.total.functions (partOver Y U)) (i : Fin k) :
      (m i).map.pullTo (HarmonicSpinor.top_le_partOver (m i) h) a =
        (m i).map.pullTo (top_le_lineImage (m i)) (Y.total.restrict (hW ⟨i⟩) a) :=
    congrArg (fun r : SuperCommAlgebra.Hom _ _ => r a)
      ((m i).map.pullTo_comp_restrict (top_le_lineImage (m i)) (hW ⟨i⟩)).symm
  have hu (s : ∀ i : ULift.{u} (Fin k), Y.total.functions (lineImage (m i.down))) :=
    existsUnique_glue hW hU s fun i j => eq_of_locally_eq fun y hy => by
      obtain ⟨⟨t, ht⟩, t', ht'⟩ := hy
      obtain rfl : t = t' := Subtype.ext ((hp _ t).symm.trans
        ((congrArg Y.proj (ht.trans ht'.symm)).trans (hp _ t')))
      obtain rfl : i = j := ULift.ext _ _ ((u t y ((congrArg Y.proj ht.symm).trans (hp _ t))).unique
        ht ht')
      exact ⟨_, le_rfl, ⟨⟨t, ht⟩, t, ht'⟩, rfl⟩
  refine ⟨fun a a' e => (hu fun i => Y.total.restrict (hW i) a').unique (fun i => ?_) fun _ => rfl,
    fun x => ?_⟩
  · exact (bijective_pullTo_lineImage (m i.down)).1
      ((key a _).symm.trans ((congrFun e i.down).trans (key a' _)))
  · choose s hs using fun i => (bijective_pullTo_lineImage (m i)).2 (x i)
    obtain ⟨a, ha, -⟩ := hu fun i => s i.down
    exact ⟨a, funext fun i => (key a i).trans ((congrArg _ (ha ⟨i⟩)).trans (hs i))⟩

/-- Over an open set with a frame every harmonic spinor is the spinor of an odd function on the
family. -/
theorem HarmonicSpinor.surjective_ofFunction (φ₀ : Y.Frame (S.sub U) k) (hb : φ₀.base = S.incl U) :
    Function.Surjective (ofFunction (Y := Y) (U := U)) := by
  have h : φ₀.IsOver U := by
    rw [Frame.IsOver, hb]
    exact fun t _ => t.2
  intro ψ
  obtain ⟨a, ha⟩ := (bijective_pullTo_frame φ₀ hb h).2 fun i =>
    ThetaPair.mk 0 (ψ.coeff (φ₀.map i) h).1
  have ha' : (Y.total.functions (partOver Y U)).parity a = -a :=
    (bijective_pullTo_frame φ₀ hb h).1 (funext fun i => by
      refine (((φ₀.map i).map.pullTo (top_le_partOver (φ₀.map i) h)).map_parity a).trans
        (Eq.trans ?_ (map_neg ((φ₀.map i).map.pullTo _).toAlgHom a).symm)
      refine (congrArg _ (congrFun ha i)).trans (Eq.trans ?_ (congrArg Neg.neg (congrFun ha i)).symm)
      exact ThetaPair.ext ((map_zero _).trans neg_zero.symm)
        (congrArg Neg.neg (ψ.coeff (φ₀.map i) h).2))
  exact ⟨⟨a, ha'⟩, (bijective_coords φ₀ hb h).1 (funext fun i =>
    Subtype.ext (congrArg ThetaPair.coeff (congrFun ha i)))⟩

/-- The pullback of a function of the parameters along a line in the family. -/
theorem pullTo_pullback_proj {f : Hom T S} (φ : Isometry f (line T) Y)
    (h : ⊤ ≤ Opens.comap f.toContinuousMap U) (b : S.functions U) :
    φ.map.pullTo (HarmonicSpinor.top_le_partOver φ h) (Y.proj.pullback U b) =
      ThetaPair.mk (f.pullTo h b) 0 := by
  have h₁ := congrArg (fun r : SuperCommAlgebra.Hom _ _ => r b)
    ((Y.proj.pullTo_comp_pullTo φ.map le_rfl (HarmonicSpinor.top_le_partOver φ h)).trans
      ((Hom.pullTo_congr φ.proj_comp _ fun t _ => h (x := t) trivial).trans
        (f.pullTo_comp_pullTo (oddLineProj T) h le_rfl).symm))
  refine (congrArg (φ.map.pullTo (HarmonicSpinor.top_le_partOver φ h))
    (Y.total.restrict_refl _ _)).symm.trans (h₁.trans ?_)
  exact ThetaPair.ext (T.restrict_refl _ _) (map_zero (T.restrict _).toAlgHom)

/-- The spinor of an odd function is zero exactly if the function is constant along the fibres: near
each point it is a function of the parameters. -/
theorem HarmonicSpinor.ofFunction_eq_zero_iff (a : (Y.total.functions (partOver Y U)).oddPart) :
    ofFunction a = 0 ↔ ∀ y ∈ partOver Y U, ∃ (V : Opens S.space) (W : Opens Y.total.space)
      (hW : W ≤ partOver Y U) (hV : W ≤ partOver Y V) (b : S.functions V), y ∈ W ∧
        Y.total.restrict hW a.1 = Y.total.restrict hV (Y.proj.pullback V b) := by
  constructor
  · intro h y hy
    obtain ⟨c, hc, hyc⟩ := Y.exists_chart y
    have hi := (Y.isOpenEmbedding c hc).1
    let V : Opens S.space := ⟨Y.proj '' c.domain, image_eq_range _ _ ▸ hi.isOpen_range⟩ ⊓ U
    obtain ⟨e, he⟩ := exists_isometry hc (S.incl V) fun t => t.2.1
    have hp (t) : Y.proj (e.map t) = t.1 :=
      congrArg (fun k : Hom (oddLine (S.sub V)) S => k t) e.proj_comp
    have hV : lineImage e ≤ partOver Y V := by
      rintro _ ⟨t, rfl⟩
      exact (congrArg (· ∈ V) (hp t)).mpr t.2
    have hW : lineImage e ≤ partOver Y U := fun z hz => (hV hz).2
    have hVU : ⊤ ≤ Opens.comap (S.incl V).toContinuousMap U := fun t _ => t.2.2
    have hVV : ⊤ ≤ Opens.comap (S.incl V).toContinuousMap V := fun t _ => t.2
    let x := e.map.pullTo (top_le_partOver e hVU) a.1
    have hx : x = ThetaPair.mk (ThetaPair.const x) 0 :=
      ThetaPair.ext rfl (congrArg (fun ψ : HarmonicSpinor Y U => (ψ.coeff e hVU).1) h)
    have hT : V ≤ subImage (⊤ : Opens V) := fun t ht => ⟨⟨t, ht⟩, trivial, rfl⟩
    refine ⟨V, lineImage e, hW, hV, S.restrict hT (ThetaPair.const x), ⟨⟨Y.proj y, ⟨y, hyc, rfl⟩, hy⟩,
      congrArg Subtype.val (hi.injective (a₁ := ⟨_, he.1 (x := _) trivial⟩) (a₂ := ⟨y, hyc⟩)
        (hp _))⟩, (bijective_pullTo_lineImage e).1 ?_⟩
    have h₁ := congrArg (fun r : SuperCommAlgebra.Hom _ _ => r a.1)
      (e.map.pullTo_comp_restrict (top_le_lineImage e) hW)
    have h₂ := congrArg (fun r : SuperCommAlgebra.Hom _ _ =>
        r (Y.proj.pullback V (S.restrict hT (ThetaPair.const x))))
      (e.map.pullTo_comp_restrict (top_le_lineImage e) hV)
    refine h₁.trans (hx.trans (Eq.trans ?_ (h₂.trans (pullTo_pullback_proj e hVV _)).symm))
    refine congrArg (fun b => ThetaPair.mk b 0) (Eq.symm ?_)
    exact (S.restrict_restrict _ _ _).trans ((S.restrict_restrict _ _ _).trans (S.restrict_refl _ _))
  · intro H
    refine ext fun {T f} φ h => Subtype.ext (eq_of_onGlobal_incl fun t => ?_)
    obtain ⟨V, W, hW, hV, b, hy, e⟩ := H (φ.map t) (top_le_partOver φ h (x := t) trivial)
    let O : Opens T.space := Opens.comap φ.map.toContinuousMap W
    refine ⟨O, hy, ((coeff_comp_one _ φ (T.incl O) h fun t _ => h (x := t.1) trivial).symm.trans
      ?_).trans (map_zero (T.incl O).onGlobal.toAlgHom).symm⟩
    let ψ := φ.comp (lineIsometry (T.incl O) 1)
    have hψ : ⊤ ≤ Opens.comap ψ.map.toContinuousMap W := fun t _ => t.2
    have hf : ⊤ ≤ Opens.comap (f.comp (T.incl O)).toContinuousMap V := fun t _ =>
      (congrArg (fun k : Hom (oddLine T) S => k t.1 ∈ V) φ.proj_comp).mp (hV t.2)
    have h₁ := congrArg (fun r : SuperCommAlgebra.Hom _ _ => r a.1)
      (ψ.map.pullTo_comp_restrict hψ hW)
    have h₂ := congrArg (fun r : SuperCommAlgebra.Hom _ _ => r (Y.proj.pullback V b))
      (ψ.map.pullTo_comp_restrict hψ hV)
    exact congrArg ThetaPair.coeff (h₁.symm.trans ((congrArg (ψ.map.pullTo hψ) e).trans
      (h₂.trans (pullTo_pullback_proj ψ hf b))))

/-- The odd coordinate as a harmonic spinor on the trivial family: its value is one in the frame
given by the coordinate, and the translations by odd parameters do not change it. -/
theorem HarmonicSpinor.exists_coeff_eq_sign (S : Supermanifold.{u}) :
    ∃ ψ : HarmonicSpinor (line S) ⊤, ∀ {T : Supermanifold.{u}} (f : Hom T S)
      (g : OddIsometry (T.functions ⊤)), (ψ.coeff (lineIsometry f g) le_rfl : T.functions ⊤) =
        g.sign :=
  ⟨ofFunction ⟨oddTheta _, oddTheta_mem _⟩, fun f g =>
    congrArg ThetaPair.coeff (oddLineMap_onGlobal f g)⟩

end RefinedNotions

end
